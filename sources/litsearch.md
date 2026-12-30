# Search log

> This package omits the external scripts described here.

Claim: Logarithmic growth of the critical dimension of the N-th mass level of four-point string amplitudes
Written with the external script (the literature-search skill).

## Budget

Read 2026-12-25T12:32:10Z (the external script -b, exit 0):

```
scholar provider: serper (requested: auto)
caps: SERPER_HOUR_STOP=200 SERPER_DAY_STOP=1500 SERPER_POD_MONTH_CAP=250 SERPER_CREDIT_CAP=52400 SCHOLAR_HOUR_STOP=45 SCHOLAR_MONTH_FLOOR=6 POD_SCHOLAR_MONTH_CAP=40 CORE_MINUTE_CAP=8 CORE_DAY_CAP=950
scholar searches this month, all pods: 486
core requests in the last minute: 3; today (UTC): 338
reservations with no outcome: 0 in flight, 0 abandoned (both counted toward the caps)
serper key: present (ok)
serper credits logged: 521; cap: 52400; cap remaining: 51879
serper searches in the last hour: 190 (stop 200)
serper searches in the last 24 hours: 520 (stop 1500)
```

Not recorded: 218 lines on the local ledger and on other searches' usage.

## Restatements

Common data (kept in both): `r >= 1` fixed integer, `k in {1,2}`, every `N >= 2r+1`, `Q_{N,r}(x) = prod_{j=r}^{N-r}(x-(N-2j)/N)`, `D > 3` real, `lambda = (D-3)/2`; claim: the largest `D` with all Gegenbauer coefficients of `Q^k` nonnegative is `8r(log N+gamma)+O(1/log N)` (k=2), `2r(log N+gamma)+2+O(1/log N)` (k=1), as `N -> infinity` with `r` fixed.

- **A. Harmonic analysis: positive definite zonal functions on spheres (Schoenberg).** For integer `D >= 4` the function `x -> Q(x)^k`, `x = <u,v>`, is a positive definite kernel on the unit sphere `S^{D-2}` in `R^{D-1}` if and only if all coefficients in `C_l^{((D-3)/2)}` are `>= 0`. The claim asks for the largest sphere dimension on which the explicit polynomial with equally spaced zeros (or its square) is positive definite, and says it grows like `log deg`. Normalization: `C_l^{(lambda)}(1) > 0`, so rescaling to value 1 at `x=1` does not change signs. Real non-integer `D` has no sphere, only the ultraspherical expansion. Own terms: positive definite functions on spheres, Schoenberg coefficients, dimension walks, connection coefficients, ultraspherical expansion with nonnegative coefficients. A broader theorem would bound the maximal dimension for polynomials with prescribed zeros.
- **B. Probability: ultraspherical (Bingham) random walks and hypergroups.** After division by `Q(1)^k > 0`, nonnegativity of all coefficients says `Q(x)^k/Q(1)^k = E[ C_L^{(lambda)}(x)/C_L^{(lambda)}(1) ]` for a random spin `L` on `{0,...,kd}`: `Q^k` is the characteristic function of a probability law on the dual ultraspherical (Gegenbauer polynomial) hypergroup with index `lambda`. The claim asks for the largest index `lambda_N` for which this law exists and gives `lambda_N ~ 4r log N` (k=2), `~ r log N` (k=1). Own terms: Gegenbauer polynomial hypergroup, spherical random walk, nonnegative linearization, mixture of ultraspherical polynomials. The dictionary is exact for real `lambda > 0`; whether the hypergroup literature treats equally spaced zeros is only a search lead.

Search outcomes for the restatements:

- A was searched on Scholar (keyed): "positive definite functions on spheres largest dimension polynomial equally spaced zeros nonnegative Gegenbauer coefficients" and "Gegenbauer coefficients of polynomials with equally spaced zeros asymptotics nonnegative ultraspherical expansion parameter growing with degree"; also on zbMATH and the web. Judged from titles and snippets: general criteria for positive definiteness, dimension walks and Schoenberg coefficients of kernels. None of the returned titles treats polynomials with prescribed equally spaced zeros or a maximal dimension growing with the degree.
- B was searched on CORE (keyed): "ultraspherical polynomial hypergroup random walk sphere nonnegative Gegenbauer expansion polynomial largest index" and "ultraspherical hypergroup positive definite polynomial dimension Schoenberg coefficients spherical random walk". One further CORE query met a rate limit and was replaced by the second of these. Judged from titles: hypergroup harmonic analysis and general random walks, no law for a largest index.

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-25T12:38:58Z | oeis |  |  | Gegenbauer Veneziano | 0 | 0 | records/20261225T123858Z-oeis-gegenbauer-veneziano.json |
| 2026-12-25T12:38:58Z | hexagon |  |  | Virasoro-Shapiro positivity critical dimension Gegenbauer | 0 | 0 | records/20261225T123858Z-hexagon-virasoro-shapiro-positivity-critical-dim.json |
| 2026-12-25T12:38:58Z | zbmath |  |  | string amplitude unitarity critical dimension partial wave |  | 0 | error: HTTP 502: <!DOCTYPE HTML PUBLIC "-//W3C//DTD HTML 4.01//EN" "http://www.w3.org/TR/html4/strict.dtd"> <html><head> <title>502 Proxy Error</title> </head><body> <h1>Proxy Error</h1> <p>The proxy server received a |
| 2026-12-25T12:38:58Z | datacite |  |  | Virasoro-Shapiro AND (positivity OR Gegenbauer OR unitarity) | 31 | 10 | records/20261225T123858Z-datacite-virasoro-shapiro-and-positivity-or-gegen.json |
| 2026-12-25T12:42:13Z | oeis |  |  | Virasoro-Shapiro | 0 | 0 | records/20261225T124213Z-oeis-virasoro-shapiro.json |
| 2026-12-25T12:42:13Z | hexagon |  |  | Veneziano amplitude positivity | 0 | 0 | records/20261225T124213Z-hexagon-veneziano-amplitude-positivity.json |
| 2026-12-25T12:42:13Z | openalex |  |  | Virasoro-Shapiro amplitude partial wave positivity critical dimension | 136 | 10 | records/20261225T124213Z-openalex-virasoro-shapiro-amplitude-partial-wave.json |
| 2026-12-25T12:42:13Z | scholar |  | novelty | positive definite functions on spheres largest dimension polynomial equally spaced zeros nonnegative Gegenbauer coefficients |  | 10 | records/20261225T124213Z-scholar-positive-definite-functions-on-spheres-l.json |
| 2026-12-25T12:42:13Z | zbmath |  |  | unitarity tree-level string amplitudes | 22 | 10 | records/20261225T124213Z-zbmath-unitarity-tree-level-string-amplitudes.json |
| 2026-12-25T12:42:14Z | scholar |  | novelty | string amplitude residues partial wave positivity critical dimension mass level logarithmic growth Gegenbauer |  | 10 | records/20261225T124214Z-scholar-string-amplitude-residues-partial-wave-p.json |
| 2026-12-25T12:42:13Z | core |  | novelty | ultraspherical polynomial hypergroup random walk sphere nonnegative Gegenbauer expansion polynomial largest index | 10959778 | 10 | records/20261225T124213Z-core-ultraspherical-polynomial-hypergroup-ran.json |
| 2026-12-25T12:42:13Z | datacite |  |  | Veneziano AND (positivity OR Gegenbauer OR "critical dimension") | 98 | 10 | records/20261225T124213Z-datacite-veneziano-and-positivity-or-gegenbauer-o.json |
| 2026-12-25T12:42:20Z | datacite |  |  | Eberhardt AND (unitarity OR string amplitudes) | 26 | 10 | records/20261225T124220Z-datacite-eberhardt-and-unitarity-or-string-amplit.json |
| 2026-12-25T12:42:49Z | arxiv |  |  | abs:Veneziano AND abs:positivity | 31 | 10 | records/20261225T124249Z-arxiv-abs-veneziano-and-abs-positivity.json |
| 2026-12-25T12:44:48Z | oeis |  |  | 9,250,1616 | 0 | 0 | records/20261225T124448Z-oeis-9-250-1616.json |
| 2026-12-25T12:44:48Z | openalex |  |  | cites:W4214526127 | 72 | 72 | records/20261225T124448Z-openalex-cites-w4214526127.json |
| 2026-12-25T12:44:48Z | scholar |  | novelty | Gegenbauer coefficients of polynomials with equally spaced zeros asymptotics nonnegative ultraspherical expansion parameter growing with degree |  | 10 | records/20261225T124448Z-scholar-gegenbauer-coefficients-of-polynomials-w.json |
| 2026-12-25T12:44:48Z | datacite |  |  | Mizera AND (unitarity OR "partial wave" OR Gegenbauer) | 13 | 10 | records/20261225T124448Z-datacite-mizera-and-unitarity-or-partial-wave-or.json |
| 2026-12-25T12:45:29Z | openalex |  |  | cites:W4403714885 | 6 | 6 | records/20261225T124529Z-openalex-cites-w4403714885.json |
| 2026-12-25T12:45:29Z | scholar |  | novelty | "critical dimension" "mass level" Virasoro-Shapiro partial wave coefficients become negative large level growth |  | 10 | records/20261225T124529Z-scholar-critical-dimension-mass-level-virasoro-s.json |
| 2026-12-25T12:45:31Z | openalex |  |  | cites:W4392490174 | 14 | 14 | records/20261225T124531Z-openalex-cites-w4392490174.json |
| 2026-12-25T12:45:29Z | core |  | novelty | ultraspherical hypergroup positive definite polynomial dimension Schoenberg coefficients spherical random walk | 11112495 | 10 | records/20261225T124529Z-core-ultraspherical-hypergroup-positive-defin.json |
| 2026-12-25T12:45:32Z | openalex |  |  | cites:W4318766622 | 5 | 5 | records/20261225T124532Z-openalex-cites-w4318766622.json |
| 2026-12-25T12:45:29Z | zbmath |  |  | Partial-wave unitarity and closed-string amplitudes |  | 0 | error: HTTP 404: {'result': None, 'status': {'execution': 'Entry not found!...', 'execution_bool': False, 'internal_code': 'successful access. No results found.', 'last_id': None, 'nr_total_results': None, 'nr_request |
| 2026-12-25T12:45:34Z | openalex |  |  | cites:W4413075180 | 12 | 12 | records/20261225T124534Z-openalex-cites-w4413075180.json |
| 2026-12-25T12:45:34Z | zbmath |  |  | positive definite functions spheres Gegenbauer coefficients dimension | 3 | 3 | records/20261225T124534Z-zbmath-positive-definite-functions-spheres-gege.json |
| 2026-12-25T12:45:29Z | datacite |  |  | Jepsen AND (amplitude OR positivity OR "critical dimension") | 14 | 10 | records/20261225T124529Z-datacite-jepsen-and-amplitude-or-positivity-or-cr.json |
| 2026-12-25T12:49:31Z | arxiv |  |  | abs:"Virasoro-Shapiro" AND (abs:unitarity OR abs:positivity OR abs:"partial wave") | 16 | 16 | records/20261225T124931Z-arxiv-abs-virasoro-shapiro-and-abs-unitarity-o.json |
| 2026-12-25T12:49:41Z | scholar |  | novelty | Partial-wave unitarity and closed-string amplitudes |  | 1 | records/20261225T124941Z-scholar-partial-wave-unitarity-and-closed-string.json |
| 2026-12-25T12:49:41Z | zbmath |  |  | Soldate closed-string amplitudes |  | 0 | error: HTTP 404: {'result': None, 'status': {'execution': 'Entry not found!...', 'execution_bool': False, 'internal_code': 'successful access. No results found.', 'last_id': None, 'nr_total_results': None, 'nr_request |
| 2026-12-25T12:49:41Z | hexagon |  |  | string amplitude critical dimension | 0 | 0 | records/20261225T124941Z-hexagon-string-amplitude-critical-dimension.json |
| 2026-12-25T12:49:41Z | openalex |  |  | Soldate partial wave unitarity closed string amplitudes | 68 | 10 | records/20261225T124941Z-openalex-soldate-partial-wave-unitarity-closed-st.json |

## Candidates

| id | engine | source | title | verdict | passage |
|---|---|---|---|---|---|
| C1 | arxiv | arXiv:2506.05253 | The Veneziano Amplitude in any Dimension and a Virasoro-Shapiro Partial Amplitude | relative | The bound D ≤ 57 comes from the spin-8 partial wave |
| C2 | arxiv | arXiv:2211.01611 | Adelic Amplitudes and Intricacies of Infinite Products | relative | wave positivity is not violated until the number of spacetime dimensions exceeds 57 |
| C3 | web | https://github.com/tin0d0/grav-smatrix-bootstrap-lean | phase12_string_uniqueness_satellite.md (theory note, grav-smatrix-bootstrap-lean) | relative | **Leading large-$n$ behaviour (not a proof).** |
| C4 | datacite | doi:10.5281/zenodo.24980705 | The Quantum Gravity Frontier in Lean 4 | relative | and approaching Dcrit → 23 as c → 0 |
| C5 | arxiv | arXiv:2608.25183 | Exact All-Level Positivity of the Bosonic Veneziano Amplitude | relative | The upper bound D ≤ 26 is |
| C6 | arxiv | arXiv:2502.20372 | Positivity of the Veneziano Amplitude in Ten Dimensions | relative | type-II and heterotic string theory in D ≤ 10 |
| C7 | datacite | doi:10.5281/zenodo.25459528 | An exact positivity polygon for two Virasoro-Shapiro satellites in ten dimensions | relative | Massive partial-wave positivity of M holds exactly on the closed quadrilateral |
| C8 | arxiv | arXiv:2201.11575 | On Unitarity of Tree-Level String Amplitudes | relative | However, we were unable to turn this ap- proximate inequality into a rigorous bound |
| C9 | arxiv | arXiv:2207.08855 | Properties of infinite product amplitudes: Veneziano, Virasoro, and Coon | relative | The coefficient c3,0 is negative for d > 10 |
| C10 | arxiv | arXiv:2408.03362 | Uniqueness Criteria for the Virasoro-Shapiro Amplitude | relative | mensions, we find positivity for all λ ≥ 0. When D ≥ 9, |
| C11 | arxiv | arXiv:2406.10176 | Scattering on the Worldvolume: Amplitude Relations in Brower-Goddard String Models | relative | explicitly computed case by case and perhaps provides |
| C12 | web | doi:10.1016/0370-2693(87)90302-9 | Partial-wave unitarity and closed-string amplitudes | irrelevant | The high-energy unitarity of a closed-string four-scalar free amplitude is investigated using partial-wave analysis |
| C13 | arxiv | arXiv:2403.00906 | Positivity of the Hypergeometric Coon Amplitude | relative | The critical dimensions determined by the specific Regge trajectory are controlled by |
| C14 | arxiv | arXiv:2409.09561 | On Unitarity of the Hypergeometric Amplitude | relative | large-n asymptotics where j varies as some carefully-chosen function of n |
| C15 | arxiv | arXiv:2612.21148 | Regge residues and a limit curve of zeros in meromorphic scattering amplitudes | relative | estimate at fixed x gives no uniform control as J/n → 0. |
| C16 | arxiv | arXiv:1607.04253 | Strings from Massive Higher Spins: The Asymptotic Uniqueness of the Veneziano Amplitude | relative | The estimate (4.23) is only the leading piece in the |
| C17 | arxiv | arXiv:2212.00764 | On unitarity of the Coon amplitude | relative | positivity of the partial wave coefficients in fixed spin and Regge asymptotics |
| C18 | arxiv | arXiv:2607.27300 | Analytic Boundaries of Infinite-Spin-Tower Amplitudes from Hidden Zero | relative | Scanning all coefficients numerically, we found no critical dimension for n = 1, 2. |
| C19 | arxiv | arXiv:2303.02149 | Cutting the Coon Amplitude | relative | numerically evaluating asymptotic partial wave coefficients in the limit as s approaches |
| C20 | arxiv | arXiv:2401.13031 | Coon unitarity via partial waves or: how I learned to stop worrying and love the harmonic numbers | relative | choice of D and m |
| C21 | web | https://github.com/kolinhuang0427/open-math-results/blob/main/targets/austrin-2009-pairwise-density/TARGET.md | kolinhuang0427/open-math-results: austrin 2009 pairwise density | irrelevant | Tight Density Thresholds for Pairwise Independence & Approximation Resistance |
| C22 | web | https://github.com/kolinhuang0427/open-math-results/blob/main/targets/moore-0906.1702-barvinok-sdet-conc/TARGET.md | kolinhuang0427/open-math-results: moore 0906.1702 barvinok sdet conc | irrelevant | Barvinok's Concentration Conjecture for Symmetrized Nonabelian-Determinant Permanent Estimators |

## arXiv and web searches (WebSearch tool)

| time_utc | query | returned | outcome |
|---|---|---|---|
| 2026-12-25T12:38Z | critical dimension grows logarithmically with mass level, string residue Gegenbauer positivity, Virasoro-Shapiro | 10 | 10 results; no statement of the law |
| 2026-12-25T12:38Z | Partial-wave unitarity and closed-string amplitudes, Physics Letters B 1987 abstract | 10 | 10 results; no statement of the law |
| 2026-12-25T12:42Z | Virasoro-Shapiro residue Gegenbauer coefficients D = 23, D = 57, large level | 9 | 9 results; no statement of the law |
| 2026-12-25T12:42Z | Veneziano partial wave asymptotics uniform in spin and dimension, finitely many levels | 10 | 10 results; no statement of the law |
| 2026-12-25T12:43Z | Soldate title with abstract terms | 10 | 10 results; no statement of the law |
| 2026-12-25T12:43Z | zonal polynomial equally spaced roots positive definite on sphere, maximal dimension log of degree | 10 | 10 results; no statement of the law |
| 2026-12-25T12:43Z | critical dimension at a mass level, log growth, zeta values | 10 | 10 results; no statement of the law |
| 2026-12-25T12:45Z | critical dimension along Regge trajectories, harmonic numbers, hypergeometric Coon follow-up | 10 | 10 results; no statement of the law |
| 2026-12-25T12:45Z | Half-ladder partial waves for all n,d | 10 | 10 results; no statement of the law |
| 2026-12-25T12:49Z | Virasoro-Shapiro large level, spin sqrt(n) log n, dimension growing with level | 10 | 10 results; no statement of the law |

Times are approximate to the minute; queries are abridged.

## Reading notes

- Read closely in the sections cited in `novelty.json`: arXiv:2201.11575 (4.3), 2406.10176 (critical dimensions), 2403.00906 (4.1.2), 2409.09561 (5.2, discussion), 2612.21148 (3.2, 4), 1607.04253 (around 4.23), 2608.25183 (main text up to the recurrence), the satellite note and both Zenodo papers of Palacios Vilela. For the other papers the full text was obtained, scanned by keyword, and read at the hits.
- Names, added 2026-12-26: C4 (doi:10.5281/zenodo.24980705) is by Dore Valentino and C7 (doi:10.5281/zenodo.25459528) is by Maria A. Palacios Vilela, as DataCite lists their creators. C4 was read in its Section 5.3, which has the passage on the critical dimension. The words "both Zenodo papers of Palacios Vilela" above mean C7 and a second paper by the same author, *Angular signs, level truncation and finite reconstruction of Virasoro-Shapiro residues* (doi:10.5281/zenodo.25459661). The DataCite search of 12:38 UTC returned it, and it has no row above. It was read in full on 2026-12-26. It studies another sign condition on the residues, which it does not infer from partial-wave positivity, and it states no critical dimension.
- Added 2026-12-26: this search missed three papers by Andrei Pluzhnik on the family of C10, doi:10.5281/zenodo.21944818 (version 1.0.1: doi:10.5281/zenodo.21944908), doi:10.5281/zenodo.21949957 and doi:10.5281/zenodo.21948867. All three were read in full on that day. The first proves the exact dimension up to which the coefficient of spin 2d-2 of a closed-string level is nonnegative. So each closed-string level N ≥ 2r + 1 has a finite critical dimension, which `critical_dimension` proves again. None of the three states a law for the critical dimension at large level.
- Works citing arXiv:2201.11575, 2406.10176, 2403.00906, 2211.01611 and 2502.20372 were listed through OpenAlex and screened by title.
- Local refuter entries: Austrin 2009 (pairwise independence density) and Moore 0906.1702 (determinant estimators) were opened; both are unrelated.
- Low dimensions, added 2026-12-27: Lean theorem `positive_up_to_five` says that for `r >= 1` every level `N >= 2r+1` is positive for `3 < D <= 5`. So the words "the largest `D`" under Restatements are justified at each of these levels (`largest_dimension`, for `k in {1,2}`). For `r = 1, 2` positivity in these dimensions was known: Section 4.1 of arXiv:2201.11575 proves it for `D <= 6` (superstrings) and `D <= 10` (bosonic strings), and that section was read for this note. For `r >= 3` no separate search was made.

## Unavailable

- core: the external script exit 4 at 2026-12-25T12:44:49Z: "request failed: HTTP 429 (X-RateLimit-Retry-After: 2026-12-25T12:45:49+0000)"

## Not searched

<!-- every source not reached: books in print, paywalled sources, sites that refused -->
- Stack Exchange comment text: unsearched by keyword (site search and the API index posts only; is:comment is a post search)

- Full text of Soldate, Phys. Lett. B 186 (1987) 321: closed access in OpenAlex, no open copy found; the publisher abstract on INSPIRE was read instead.
- Printed dual-model literature of the 1970s and conference proceedings not indexed online.
- MathSciNet (subscription). Semantic Scholar did not answer within the time limit.
- Three zbMATH queries on string partial waves and the Soldate title returned no usable answer (one server error, two empty results); the zbMATH queries in the table succeeded.
- Titles returned by the Scholar and CORE restatement searches were not opened one by one.
