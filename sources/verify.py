#!/usr/bin/env python3
"""Checks for 'critical dimension of the N-th mass level'.  Self-contained; no data files; runs in about a minute.
[ID]   exact / symbolic / high-precision tests of identities used in the proof
[COEF] the coefficients of the expansion of D_N, recomputed by exact polynomial algebra
[A]    table rows by method A: signs of ALL allowed coefficients, integer arithmetic with rigorous rounding bounds
[W]    table rows by method W: truncated quadrature and adaptive sampling in a spin window (NOT certified; no sign computed this way is proved)
Only A certifies a threshold bracket. W compares sampled minima on two grids. For exact signs, a
negative coefficient of any one spin at D shows D_N <= D, and positivity of all spins at D shows D_N >= D (Section 1 of the proof).
The asymptotic theorem is proved analytically in proof.md; finite checks cannot prove it."""
import math, sys, time, os
from fractions import Fraction as F
from multiprocessing import Pool
import sympy as sp
import mpmath as mp
from mpmath.calculus.quadrature import GaussLegendre
T0 = time.time()
G, Z2, Z3, Z4, Z5 = float(mp.euler), *[float(mp.zeta(s)) for s in (2, 3, 4, 5)]
OUT = []
def check(name, ok, info=""): OUT.append((bool(ok), name, str(info)))
def law(k, r, La, terms=2):
    c = ([8*r*La, 4*Z2*r/La, (4*Z3*r-5*Z4*r*r)/La**2] if k == 2 else
         [2*r*La+2, 2*(Z2*r+Z3*r*r)/La, (4*Z3*r+5*Z4*r*r+2*(3*Z5-Z2*Z3)*r**3)/La**2])
    return sum(c[:terms+1])

# ---------------------------------------------------------------- the table of target.md
#  k, r, N, D_N, method, spin, window, law with 0/1/2 correction terms
TABLE = [(2,1,300,'51.560','A',206,None,'50.248','51.296','51.280'), (2,1,10**3,'60.877','A',462,None,'59.880','60.759','60.748'),
 (2,1,10**6,'115.605','W',28974,35610,'115.142','115.599','115.596'), (2,1,10**10,'189.104','W',4735022,5835324,'188.825','189.103','189.102'),
 (2,2,300,'103.281','A',276,None,'100.496','102.591','102.286'), (2,2,10**3,'121.792','A',634,None,'119.760','121.518','121.303'),
 (2,2,10**6,'231.175','W',40936,50232,'230.284','231.198','231.140'), (2,3,300,'155.063','A',324,None,'150.744','153.887','153.018'),
 (1,1,10**3,'17.976','A',1,None,'16.970','17.731','17.954'), (1,1,10**6,'31.245','W',1,5515,'30.785','31.181','31.241'),
 (1,1,10**12,'58.635','W',1,7185251,'58.416','58.618','58.634'), (1,2,10**3,'35.331','A',1,None,'31.940','34.104','34.985'),
 (1,2,10**6,'60.977','W',1,7157,'59.571','60.696','60.935'), (1,2,10**12,'115.475','W',1,9681505,'114.833','115.407','115.469')]
TOL = F(1, 2000)

# ---------------------------------------------------------------- method A
def qpow(N, r, k):
    """(N^d Q(y/N))^k = y^s * sum_i p_i y^(2i), exact integers"""
    p = [1]
    for j in range(r, (N+1)//2):
        c = (N-2*j)**2; q = [0]+p
        for i, a in enumerate(p): q[i] -= c*a
        p = q
    if k == 2:                                        # square by Kronecker substitution
        n = len(p); B = 64*(sum(abs(c) for c in p).bit_length()//32+2); v = sum(c << (B*i) for i, c in enumerate(p)); v = v*v
        out = []; half = 1 << (B-1); mask = (1 << B)-1
        for _ in range(2*n-1):
            c = v & mask
            if c >= half: c -= 1 << B
            out.append(c); v = (v-c) >> B
        p = out
    return (k if N % 2 == 0 else 0), p
def fixed(N, r, k, B):
    """floor(2^B * coefficient of x^n in Q^k); coefficients that are absent are exactly 0"""
    s, p = qpow(N, r, k); m = s+2*(len(p)-1)
    return {s+2*i: (c << B)//N**(m-s-2*i) for i, c in enumerate(p)}, m
def signs(A, m, lam, B, spins=None):
    """Rigorous signs (0 = undecided).  c_l = (positive) * sum_j A_{l+2j} f_j,  f_j = prod_{i<=j} (l+2i)(l+2i-1)/(4i(lam+l+i)).
    Invariants: 2^B f_j in [fh, fh+e] and 2^B A in [a, a+1), so |2^(2B) sum - S| <= err with err as accumulated below."""
    p, q = lam.numerator, lam.denominator; res = {}
    for l in (spins if spins is not None else range(m % 2, m+1, 2)):
        fh = 1 << B; e = S = err = 0
        for j in range((m-l)//2+1):
            if j:
                nu = (l+2*j)*(l+2*j-1)*q; de = 4*j*(p+q*(l+j)); fh = fh*nu//de; e = e*nu//de+2
            a = A.get(l+2*j, 0); S += a*fh; err += (abs(a)+1)*e+fh
        res[l] = 1 if S > err else (-1 if S < -err else 0)
    return res
def direct(N, r, k, lam):
    """independent route over Q: subtract explicit Gegenbauer polynomials"""
    poly = [F(1)]
    for _ in range(k):
        for j in range(r, N-r+1):
            a = F(N-2*j, N); q = [F(0)]+poly
            for i, c in enumerate(poly): q[i] -= a*c
            poly = q
    m = len(poly)-1; C = [[F(1)], [F(0), 2*lam]]
    for n in range(2, m+1):
        a = [F(0)]+[2*(n+lam-1)*c/n for c in C[-1]]
        for i, c in enumerate(C[-2]): a[i] -= (n+2*lam-2)*c/n
        C.append(a)
    out = {}
    for l in range(m, -1, -1):
        c = poly[l]/C[l][l]; out[l] = c
        for i, e in enumerate(C[l]): poly[i] -= c*e
    return out
def row_A(row):
    k, r, N, dn, _, l, _, *_ = row; T = time.time(); B = int(1.45*N)+300; A, m = fixed(N, r, k, B); D = F(dn)
    lo = signs(A, m, (D-TOL-3)/2, B); hi = signs(A, m, (D+TOL-3)/2, B, [l])
    ok = len(lo) == k*(N-2*r+1)//2+1 and min(lo.values()) == 1 and hi[l] == -1
    check(f"[A] k={k} r={r} N={N}: |D_N - {dn}| <= 0.0005", ok, f"all {len(lo)} allowed spins > 0 at -0.0005; spin {l} < 0 at +0.0005; {time.time()-T:.1f}s")

# ---------------------------------------------------------------- method W
class Level:
    """Exact, for allowed l: c_l = pos * int_0^(N/2) R(a) 2F1(-l,l+2lam;lam+1/2;a/N) a^(lam-1/2)(1-a/N)^(lam-1/2) da,
    R(a) = [Gamma(N-r+1-a)/(Gamma(N-r+1) Gamma(r-a))]^k.  Numerical approximation: the integral is cut at a point A <= N/2 chosen by a
    heuristic, the 2F1 series after nt terms, and the moments are computed by Gauss-Legendre in sqrt(a).  No error bound is proved.  The
    cut at A can change the sign, for example for k=1, r=1, N=200, spin 1 at D=15.13038659380106648, very close to a zero of c_1."""
    def __init__(s, N, r, k, extra=0):
        L = math.log(N); La = L+G; la = law(k, r, La)/2+3; mp.mp.dps = 30+int(L)
        main = la*(math.log(la/(k*L))-1)-k*r*L*(k-1); A = r+3
        while A < N/2 and la*math.log(A)+k*float(mp.loggamma(N-r+1-A)-mp.loggamma(N-r+1)+mp.loggamma(A-r+1)) > main-23: A += .5
        A = min(A+extra, N/2); s.n, s.N, s.r, s.k = N, mp.mpf(N), r, k
        # For k=2 the leading term of sqrt(N*Yw) is sqrt(1.6) times
        # the leading critical spin 2*sqrt(r*N)*La. For k=1 this is
        # a search scale of order sqrt(N*log(N)) at fixed r.
        s.Yw = (4*r*La**2 if k == 2 else r*L)*1.6+10
        arg = 2*math.sqrt(s.Yw*A); mp.mp.dps = s.dps = int(arg*.45+4*r*L/2.3+30)+5*extra; s.nt = int(arg*1.5+60)
        M = max(4, int(arg/12)+2)+2*extra; Bd = mp.sqrt(mp.mpf(A)); s.pts = []; lg = mp.loggamma(s.N-r+1)
        for x_, w in GaussLegendre(mp.mp).calc_nodes(5, mp.mp.prec+20):
            for i in range(M):
                b = Bd*(i+(1+x_)/2)/M; a = b*b
                s.pts.append((a, w*Bd/M*b*mp.exp(k*(mp.loggamma(s.N-r+1-a)-lg))*mp.rgamma(r-a)**k))
    def set_D(s, D):
        mp.mp.dps = s.dps; s.lam = lam = (mp.mpf(D.numerator)/D.denominator-3)/2; s.zeta = s.k*(mp.log(s.N)+mp.euler)
        v = [w*mp.exp((lam-.5)*(mp.log(a)+mp.log1p(-a/s.N))) for a, w in s.pts]; al = [a/s.N for a, _ in s.pts]; s.co = []; pre = mp.mpf(1)
        for n in range(s.nt):
            s.co.append(pre*mp.fsum(v)); v = [p*q for p, q in zip(v, al)]; pre /= (lam+.5+n)*(n+1)
        s.scale = s.zeta**(lam+.5+s.k)/mp.gamma(lam+.5)
    def f(s, l):
        """numerical estimate of a positive multiple of c_l, from the truncated quadrature and the finite series; its sign is not certified"""
        t, S = mp.mpf(1), mp.mpf(0)
        for n, c in enumerate(s.co):
            S += t*c; t *= mp.mpf(n-l)*(l+2*s.lam+n)
            if t == 0: break
        return S*mp.exp((l+s.lam)**2/(s.N*s.zeta))*s.scale
    def minimum(s, npt):
        """Return the smallest sampled f, its spin and the window end.

        Round the grid in (l+lam)^2 to allowed spins, capping at the
        degree. Its last spin bounds the search. Refine gaps beside the
        current best spin, on one side only at an endpoint. Try a
        parabolic step at an interior point. Ties go to the smaller spin.
        Stop when no proposal adds a spin, without requiring strict
        inequalities or certifying a minimum over unsampled spins.
        Raise after 80 rounds if refinement has not stopped.
        """
        d = s.k*(s.n-2*s.r+1)
        par = d % 2
        lam = float(s.lam)

        def sp_(x):
            return max(par, min(d, par + 2*round((x-par)/2)))

        end = sp_(math.sqrt(s.n*s.Yw/1.05)-lam)

        def allowed(l):
            return par <= l <= end and l % 2 == par

        seeds = {sp_(math.sqrt(s.n*s.Yw/1.05*i/npt)-lam)
                 for i in range(npt)}
        seeds.update((par, par+2, par+4, end))
        fv = {l: s.f(l) for l in sorted(seeds) if allowed(l)}
        for _ in range(80):
            o = sorted(fv); b = min(o, key=fv.get); i = o.index(b); new = []
            if i > 0 and o[i-1] < b-2: new.append(sp_((o[i-1]+b)/2))
            if i < len(o)-1 and o[i+1] > b+2: new.append(sp_((o[i+1]+b)/2))
            if 0 < i < len(o)-1:
                x0, x1, x2 = [(l+lam)**2 for l in o[i-1:i+2]]; y0, y1, y2 = [float(fv[l]) for l in o[i-1:i+2]]; den = (x1-x0)*(y1-y2)-(x1-x2)*(y1-y0)
                if den:
                    v = x1-.5*((x1-x0)**2*(y1-y2)-(x1-x2)**2*(y1-y0))/den
                    if v > lam*lam: q = sp_(math.sqrt(v)-lam); new += [q-2, q, q+2]
            new = sorted({l for l in new if allowed(l) and l not in fv})
            if not new: return fv[b], b, end
            for l in new: fv[l] = s.f(l)
        raise RuntimeError("spin minimisation did not terminate")
def row_W(row):
    k, r, N, dn, _, l, win, *_ = row; T = time.time(); D = F(dn); lev = Level(N, r, k); res = []
    for DD in (D-TOL, D+TOL):
        lev.set_D(DD); a = lev.minimum(36); b = lev.minimum(90 if k == 2 else 150)      # require agreement of the sampled minima
        res.append((a, a[1] == b[1] and a[0] == b[0]))
    (lo, st1), (hi, st2) = res
    ok = st1 and st2 and lo[0] > 0 > hi[0] and abs(hi[1]-l) <= (0 if k == 1 else max(2, 1e-4*l)) and abs(hi[2]-win) <= 1e-3*win+2
    est = float(D-TOL)+float(2*TOL)*float(lo[0]/(lo[0]-hi[0]))
    check(f"[W] k={k} r={r} N={N:.0e}: sampled minima change sign across {dn} +/- 0.0005", ok,
          f"~{est:.6f}, spin {hi[1]}, window end {hi[2]}, sampled min {float(lo[0]):.2e} / {float(hi[0]):.2e}, grid-stable; {time.time()-T:.1f}s")
def cross(_):
    """quadrature engine against rigorous signs, against changed quadrature parameters, and near the estimated zero"""
    T = time.time(); lev = Level(1000, 1, 2); lev.set_D(F('60.877')+TOL); q = [lev.f(l) for l in range(300, 562, 2)]
    A, m = fixed(1000, 1, 2, 1750); s = signs(A, m, (F('60.877')+TOL-3)/2, 1750, range(300, 562, 2))
    check("[W] quadrature signs = rigorous signs, N=1000, spins 300..560, D=60.8775", [1 if x > 0 else -1 for x in q] == list(s.values()) and -1 in s.values(), f"{list(s.values()).count(-1)} negative; {time.time()-T:.1f}s")
    T = time.time(); D = F('115.6047'); a = Level(10**6, 1, 2); b = Level(10**6, 1, 2, 2); a.set_D(D); b.set_D(D); w = 0
    for l in (0, 10000, 28000, 28974, 29500, 35000): x, y = a.f(l), b.f(l); w = max(w, abs(x-y)/max(1e-6, abs(x)))
    check("[W] two quadrature settings agree, k=2 r=1 N=1e6", w < 1e-6, f"max rel. difference {float(w):.1e}; {time.time()-T:.1f}s")
    v = []
    for DD in ('115.6045', '115.6050', '115.6065'): a.set_D(F(DD)); v.append(a.f(28974))
    check("[W] k=2 r=1 N=1e6: estimated f(28974) positive at 115.6045, negative at 115.6050 and 115.6065", v[0] > 0 > v[1] > v[2], " ".join(f"{float(x):.1e}" for x in v))

# ---------------------------------------------------------------- [ID]
def id_algebra(_):
    ok = True
    for k in (1, 2):
        for r in (1, 2, 3):
            for N in range(2*r+1, 2*r+8):
                A, m = fixed(N, r, k, 400)
                for lam in (F(1, 3), F(3, 2), F(10), F(27)):
                    d = direct(N, r, k, lam); s = signs(A, m, lam, 400)
                    for l, c in d.items():
                        want = (c > 0)-(c < 0)
                        ok &= (s[l] == want if want else s[l] == 0) if l in s else c == 0
    check("[ID] rigorous sign routine = direct Gegenbauer algebra over Q; wrong-parity coefficients vanish", ok)
    ok = True
    for D in (F(4), F(10), F(41, 4), F(14), F(35, 2), F(18), F(30)):
        c = direct(5, 1, 1, (D-3)/2)[0]; v = 9*D*D-250*D+1616; ok &= (c > 0) == (v > 0) and (c < 0) == (v < 0)
    neg = [any(c < 0 for c in direct(5, 1, 1, (F(n, 4)-3)/2).values()) for n in range(13, 200)]
    check("[ID] one spin is not monotone in D (k=1,r=1,N=5,l=0: 9D^2-250D+1616), 'some spin negative' is", ok and neg == sorted(neg))
    def Acoef(N, r, k):
        p = [F(1)]
        def mul(p, q):
            o = [F(0)]*(len(p)+len(q)-1)
            for i, a in enumerate(p):
                for j, b in enumerate(q): o[i+j] += a*b
            return o
        for i in range(r, N-r+1):
            x = F(N-2*i, N)
            for _ in range(k):
                if x > 0: p = mul(p, [F(1), -2*(2*x*x-1), F(1)])
                elif x == 0: p = mul(p, [F(1), F(1)])
        return p
    def poch(a, n):
        x = F(1)
        for i in range(n): x *= a+i
        return x
    ok = True
    for k in (1, 2):
        for r in (1, 2):
            for N in range(2*r+1, 2*r+8):
                A = Acoef(N, r, k); deg = len(A)-1; ok &= deg == k*(N-2*r+1)
                for lam in (1, 2, 5, 10):
                    d = direct(N, r, k, F(lam))
                    for l in range(deg % 2, deg+1, 2):
                        p = (deg-l)//2; a = [poch(F(1-lam), i)*poch(F(l+1), i)/(math.factorial(i)*poch(F(l+lam+1), i)) for i in range(p+2)]
                        v = sum((a[i]-(a[i-1] if i else 0))*A[p-i] for i in range(p+1)); ok &= (v > 0) == (d[l] > 0) and (v < 0) == (d[l] < 0)
    check("[ID] Lemma 2.1 (one-variable coefficient formula)", ok)
    x = sp.symbols('x'); ok = True
    for l in range(0, 7):
        for a, b in ((sp.Rational(7, 2), sp.Rational(3, 2)), (sp.Integer(5), sp.Rational(9, 4))):
            rhs = sum((b+l-2*i)/b*sp.rf(a, l-i)*sp.rf(a-b, i)/(sp.factorial(i)*sp.rf(b+1, l-i))*sp.gegenbauer(l-2*i, b, x) for i in range(l//2+1))
            ok &= sp.expand(sp.gegenbauer(l, a, x)-rhs) == 0
    check("[ID] connection formula (1.1)", ok)
def id_analytic(_):
    mp.mp.dps = 30; worst = mp.mpf(0)
    for k, r, N, u, th in ((2, 1, 40, .3, .7), (1, 1, 41, .5, .2), (2, 2, 37, .25, 1.3), (1, 3, 50, .4, 1.0)):
        u, th = mp.mpf(u), mp.mpf(th); s, ch = mp.sinh(u), mp.cosh(u); tau = mp.sin(th)/s; psi = lambda i: mp.acos(1-mp.mpf(2*i)/N)
        g = lambda w: mp.mpf(k)/2*sum(mp.log(abs(mp.cosh(2*w)-mp.cos(2*psi(i)))) for i in range(r, N-r+1)); H = 200
        Mf = lambda t: N*mp.fsum(mp.exp(-2*h*u)*(1-mp.cos(2*h*t))/(h*(4*h*h-1)) for h in range(1, H)); E = mp.mpf(0); ps = [psi(i) for i in range(N+1)]
        for h in range(1, H):
            trap = mp.fsum(mp.cos(2*h*ps[i])*(mp.mpf(1)/2 if i in (0, N) else 1) for i in range(N+1))
            E += mp.exp(-2*h*u)/h*(trap+mp.mpf(N)/(4*h*h-1))*(1-mp.cos(2*h*th))
        B = sum(mp.log((s*s+mp.sin(psi(i)+th)**2)*(s*s+mp.sin(psi(i)-th)**2)/(s*s+mp.sin(psi(i))**2)**2) for i in range(1, r))/2
        worst = max(worst, abs(g(mp.mpc(u, th))-g(u)-(-k*Mf(th)-mp.mpf(k)/2*mp.log(1+tau**2)-k*B+k*E)))
        worst = max(worst, abs(mp.diff(Mf, th)-N*(ch*mp.sin(th)*mp.atanh(mp.cos(th)/ch)-s*mp.cos(th)*mp.atan(tau))))
    check("[ID] modulus decomposition (2.5) and derivative (2.6)", worst < mp.mpf(10)**-12, mp.nstr(worst, 3))
    w = 0                                                                          # (3.5)
    for k in (1, 2):
        for r in (1, 2, 3):
            for y in (mp.mpf('.3'), mp.mpf('-.4')):
                E = mp.exp(-mp.nsum(lambda s: mp.zeta(s)*y**int(s)/s, [2, 150])); w = max(w, abs(mp.exp(k*mp.euler*y)*mp.rgamma(-y)**k-(-y*E)**k))
    check("[ID] local expansion (3.5) of g at a=r", w < mp.mpf(10)**-20, mp.nstr(w, 3))
LOW = [(8, 1, 18.5, 1), (16, 1, 37, 1), (8, 2, 74.5, 0), (8, 2, 74.5, 379884), (16, 2, 148, 0), (16, 2, 148, 7483715282)]
def id_low(sample):
    """Lemmas 3.2 and 3.3 at a finite level N = 10^e_, r = 1, at a point (b,l) of the range (3.1)"""
    e_, k, lam, l = sample; J = 15; mp.mp.dps = 60; N = mp.mpf(10)**e_; L = mp.log(N); lg = mp.loggamma(N); z = k*(L+mp.euler)
    lam = mp.mpf(lam); b_ = lam+mp.mpf(1)/2; Y = (l+lam)**2/N; off = b_-(z if k == 1 else 2*z-1)
    ok = abs(off) <= 1 and 0 <= l <= 5*mp.sqrt(N)*L and (l-k*(10**e_-1)) % 2 == 0                               # (3.1); M >= 4 sqrt(r)+1 = 5
    fn = lambda x: 2*x*mp.exp(k*(mp.loggamma(N-x*x)-lg))*mp.rgamma(1-x*x)**k*mp.hyp2f1(-l, l+2*lam, b_, x*x/N)*mp.exp((lam-mp.mpf(1)/2)*(mp.log(x*x)+mp.log1p(-x*x/N)))
    q = mp.quad(fn, mp.linspace(0, mp.sqrt(12), 13))*mp.exp(-k*mp.euler)/(mp.gamma(b_)*z**(-b_)*mp.exp(-Y/z))
    g = lambda a: mp.exp(k*mp.euler*(a-1))*mp.rgamma(1-a)**k
    kap = [0]+[mp.factorial(i-1)*b_/z**i-mp.factorial(i)*Y/z**(i+1) for i in range(1, J+1)]; m = [mp.mpf(1), mp.mpf(0)]
    for n in range(2, J+1): m.append(sum(mp.binomial(n-1, i-1)*kap[i]*m[n-i] for i in range(2, n+1)))
    G = mp.taylor(g, kap[1], J); H3 = sum(G[j]*m[j] for j in range(4)); HJ = sum(G[j]*m[j] for j in range(J+1))
    ok &= abs(q-H3) < 20*(kap[2]**2+L**-3) and abs(q-HJ) < abs(q)/1000
    check(f"[ID] Lemmas 3.2, 3.3 inside (3.1): k={k} r=1 N=1e{e_} l={l}, b-b*={float(off):.3f}", ok, f"normalised J_l {float(q):.4e}, (3.7) with J=15 {float(HJ):.4e}, (3.8) {float(H3):.4e}")

# ---------------------------------------------------------------- [COEF]
def coef(k):
    """S_I (I=2) and delta_2 of Section 4 by exact polynomial algebra, e = 1/zeta"""
    I = 2; top = I+k; J = 3*top//2 if k == 2 else 2*top
    R, *g = sp.ring(['e', 't', 'd', 'r']+[f'z{s}' for s in range(2, J+1)], sp.QQ); e, t, d, r = g[:4]; z = dict(zip(range(2, J+1), g[4:])); fa = math.factorial
    tr = lambda x: R.from_dict({m: c for m, c in x.items() if m[0] <= top})
    kap = [None]                                                     # t stands for X when k=1
    for i in range(1, J+1):
        v = (fa(i-1)*(2*r-d*e)-fa(i)*(r-(d+t)*e)) if k == 2 else (fa(i-1)*(r+d*e)-fa(i)*t*e)
        kap.append(tr(v*e**(i-1)-(r if i == 1 else 0)))
    M = [R(1)]
    for n in range(1, J+1): M.append(tr(sum((math.comb(n-1, i-1)*tr(kap[i]*M[n-i]) for i in range(1, n+1)), R(0))))
    ex = [R(1)]
    for n in range(1, J+1): ex.append(sum((-k*z[i]*ex[n-i] for i in range(2, n+1)), R(0))/n)
    H = tr(sum(((-1)**k*ex[n-k]*M[n] for n in range(k, J+1)), R(0)))
    ok = all(m[0] >= k for m in H); ee, tt, dd, rr = sp.symbols('e t d r'); zs = {s: sp.Symbol(f'z{s}') for s in z}
    S = sp.expand(H.as_expr()/ee**k); r_ = rr; z2, z3, z4, z5 = (zs[s] for s in (2, 3, 4, 5)); ser = lambda x: sum(sp.expand(x).coeff(ee, i)*ee**i for i in range(I+1))
    if k == 2:
        ok &= sp.expand(S.coeff(ee, 0)+S.coeff(ee, 1)*ee-((tt+1)**2+dd-1+(8*tt+12)*r_*z2*ee)) == 0
        T_, D_ = sp.Integer(-1), sp.Integer(1); St = sp.diff(S, tt)
        for _ in range(5):
            T_ = ser(T_-St.subs({tt: T_, dd: D_})/2); D_ = ser(D_-S.subs({tt: T_, dd: D_}))
        ok &= ser(S.subs({tt: T_, dd: D_})) == 0 and ser(St.subs({tt: T_, dd: D_})) == 0
        val = {z2: sp.zeta(2), z4: sp.zeta(4)}
        ok &= sp.expand((D_-(1-4*r_*z2*ee-(8*r_*z3-10*r_**2*z4)*ee**2)).subs(val)) == 0 and T_.coeff(ee, 1) == -4*r_*z2
        # Y/zeta^2 = r-(d+t)e = r + 8 r z2 e^2 + O(e^3) : critical spin
        ok &= sp.expand(r_-(D_+T_)*ee).coeff(ee, 1) == 0 and sp.expand(-(D_+T_)*ee).coeff(ee, 2) == 8*r_*z2
    else:
        D_ = sp.Integer(0); S0 = S.subs(tt, 0); ok &= sp.expand(S.coeff(ee, 0)-(tt-dd)) == 0
        for _ in range(5): D_ = ser(D_+S0.subs(dd, D_))
        ok &= ser(S0.subs(dd, D_)) == 0
        want = (r_*z2+r_**2*z3)*ee+(2*r_*z3+sp.Rational(5, 2)*r_**2*z4+r_**3*(3*z5-z2*z3))*ee**2
        ok &= sp.expand((D_-want).subs({z2: sp.zeta(2), z4: sp.zeta(4)})) == 0
    # numerical value of D from delta_2 must reproduce law()
    La = 20.0; num = {rr: 3, z2: Z2, z3: Z3, z4: Z4, z5: Z5}
    val = (8*3*La+2-2*D_.subs(num).subs(ee, 1/(2*La))) if k == 2 else (2*3*La+2+2*D_.subs(num).subs(ee, 1/La)); ok &= abs(float(val)-law(k, 3, La)) < 1e-9
    check(f"[COEF] k={k}: delta_2(e) of (0.2) and the coefficients of 1/Lam, 1/Lam^2", ok, str(sp.collect(sp.expand(D_), ee)))
def law_columns(_):
    ok = all(abs(law(k, r, math.log(N)+G, j)-float(v)) <= .00051 for k, r, N, _, _, _, _, *vs in TABLE for j, v in enumerate(vs))
    check("[ID] table columns 'law with 0/1/2 correction terms'", ok)

def job(a):
    OUT.clear(); f, x = a
    try: globals()[f](x)
    except Exception as ex: check(f"{f} {str(x)[:40]} raised", False, repr(ex))
    return list(OUT)
if __name__ == "__main__":
    jobs = [('row_W', r) for r in TABLE if r[4] == 'W' and r[0] == 2]+[('cross', 0), ('id_analytic', 0), ('id_algebra', 0)]+[('id_low', x) for x in LOW]+[('row_A', r) for r in TABLE if r[4] == 'A' and r[2] == 1000]
    jobs += [('coef', 2), ('coef', 1), ('law_columns', 0)]+[('row_W', r) for r in TABLE if r[4] == 'W' and r[0] == 1]+[('row_A', r) for r in TABLE if r[4] == 'A' and r[2] < 1000]
    bad = 0; n = 0
    with Pool(min(4, os.cpu_count() or 1)) as pool:
        for res in pool.imap(job, jobs, chunksize=1):
            for ok, name, info in res:
                n += 1; bad += not ok; print("PASS" if ok else "FAIL", name, "|", info, flush=True)
    rows = sum(1 for _ in TABLE)
    print(f"{rows} table rows; {n} checks; {'ALL CHECKS PASSED' if not bad else str(bad)+' FAILED'}; {time.time()-T0:.1f}s")
    sys.exit(1 if bad or n < 32 else 0)
