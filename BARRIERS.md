# Formalization Status (`ClosedStringFourPointPositivity23`)

**Remaining barriers: 0 of 17 compared theorems. External hypotheses: 0.**

All 17 theorems in `comparator.json` are proved without a cited hypothesis. The proofs contain no `sorry` and no `native_decide`, and use only the axioms `propext`, `Classical.choice` and `Quot.sound`. `ClosedStringFourPointPositivity23/Verify.lean` prints the axioms of the public library theorems.

| # | Compared theorem | Status | Module with the proof |
|---|---|---|---|
| 1 | `amplitude_residues` | proved | `Amplitudes` |
| 2 | `partial_wave_expansion` | proved | `Expansion` |
| 3 | `one_spin_not_monotone` | proved | `Expansion` |
| 4 | `excluded_levels` | proved | `Expansion` |
| 5 | `critical_dimension` | proved | `Monotone` |
| 6 | `asymptotic_law` | proved | `Laws` |
| 7 | `full_expansion` | proved | `Laws` |
| 8 | `leading_law` | proved | `Laws` |
| 9 | `per_level_critical_dimension` | proved | `Consequences` |
| 10 | `finitely_many_violations` | proved | `Consequences` |
| 11 | `counting_violating_levels` | proved | `Consequences` |
| 12 | `critical_spin` | proved | `Consequences` |
| 13 | `positive_up_to_five` | proved | `LowDimension` |
| 14 | `largest_dimension` | proved | `LargestDimension` |
| 15 | `largest_dimension_superstrings` | proved | `LargestDimension` |
| 16 | `largest_dimension_asymptotic_law` | proved | `LargestDimension` |
| 17 | `largest_dimension_full_expansion` | proved | `LargestDimension` |

## Outside the compared theorems

- Whether all levels are positive in the dimensions 23 (Type II) and 57 (bosonic closed string) is not decided by these theorems. That these residues fail positivity above 23 and 57 is known, and is not stated in Lean. For 23 see Berman, Elvang, Geiser and Lin ([arXiv:2412.13368](https://arxiv.org/abs/2412.13368)). For 57 see Jepsen ([arXiv:2211.01611](https://arxiv.org/abs/2211.01611) and [arXiv:2506.05253](https://arxiv.org/abs/2506.05253)).
- The constants in the error terms are not explicit, so the theorems do not say from which level on the laws hold with a given accuracy.
- The numerical values of critical dimensions in `sources/target.md` are illustrations and are not stated in Lean.
- The physical cases in `amplitude_residues` are the ordered open superstring and Type II scalar factors and the ordered open and closed bosonic four-tachyon amplitudes. The pole multipliers fix the positive leading sign in `x = 1 + 2t/N`. For superstrings these are the scalar factors of the amplitudes, without the factor of momenta and polarizations. The open amplitudes are for one ordering of the external states, not summed over orderings. Positivity of the partial waves is not sufficient for unitarity. No theorem here states that it is necessary for unitarity. For superstrings the package does not derive the condition on the scalar factor from unitarity of the full amplitude.

## Earlier results that the theorems prove again

This list gives credit. No theorem takes any of these results as a hypothesis. The README and `formalization.yaml` describe the works.

- `amplitude_residues`: the residue polynomials are in Arkani-Hamed, Eberhardt, Huang and Mizera ([arXiv:2201.11575](https://arxiv.org/abs/2201.11575)).
- `one_spin_not_monotone`: the coefficient of spin 0 at level 5 is in the same work and in Wang ([arXiv:2403.00906](https://arxiv.org/abs/2403.00906)), up to normalization.
- `critical_dimension`: At parameter 2r - 1 and level N - 2r + 2, equations (6) and (7) of Cheung, Hillman and Remmen ([arXiv:2408.03362](https://arxiv.org/abs/2408.03362)) give Q squared and (27) gives Q, up to positive factors. Their finite numerical checks concern positivity. Here the large-level law controls the threshold over all spins. Bjerrum-Bohr and Jepsen ([arXiv:2406.10176](https://arxiv.org/abs/2406.10176)) define the critical dimension of a level. The descent in the dimension is stated in arXiv:2201.11575 and in Mansfield and Spradlin ([arXiv:2409.09561](https://arxiv.org/abs/2409.09561)). Chen and Yin ([arXiv:2608.25183](https://arxiv.org/abs/2608.25183), Lemma 5) derive it from the positive connection formula of the Gegenbauer polynomials, and the Lean proof uses the same idea. The overlap is this formula and the descent. Their theorem, that the open bosonic string is positive at all levels for 3 < D <= 26, is not proved here. Only its part for 3 < D <= 5 is, see the next entry. Finiteness follows for open strings from formula (A.2) of Mansfield and Spradlin, and for closed strings from Theorem 1 of Pluzhnik ([doi:10.5281/zenodo.21944908](https://doi.org/10.5281/zenodo.21944908)).
- `positive_up_to_five`: for `r = 1` and `r = 2` positivity in these dimensions was known in larger ranges. Section 4.1 of arXiv:2201.11575 proves it at all levels for D <= 6 (open superstring) and D <= 10 (open bosonic string). Mansfield ([arXiv:2502.20372](https://arxiv.org/abs/2502.20372)) treats the open superstring in ten dimensions, and Chen and Yin (arXiv:2608.25183) the open bosonic string for 3 < D <= 26. For every `r ≥ 1` and `N ≥ 2r + 1`, the Lean proof uses a separate recurrence argument at `D = 5` and then applies the same descent method as Chen and Yin via `levelPos_descend` for `3 < D ≤ 5`. For the open bosonic string `excluded_levels` covers the two levels `N = 3` and `N = 4`.

## Earlier result that supporting lemmas prove again

`Sanity.waveCoeff_level_three` and `Sanity.levelPos_level_three` are supporting lemmas and are not among the 17 compared theorems. Geiser and Lindwasser ([arXiv:2207.08855](https://arxiv.org/abs/2207.08855), Eq. (2.8)) give the coefficient of spin 0 at level 3 of the open superstring and note that it is negative for dimensions above 10. For real `D > 3` the first lemma proves the formula again in the normalization of this package, as `(10 - D)/(9(D - 1))`. The second deduces that level 3 of the open superstring is positive exactly when `D ≤ 10`.
