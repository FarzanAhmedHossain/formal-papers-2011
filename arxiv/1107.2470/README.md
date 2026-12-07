# An identity on the $2m$-th power mean value of the generalized Gauss sums (`arXiv:1107.2470v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (using `module`) of Feng Liu and Quan-Hui Yang, *An identity on the $2m$-th power mean value of the generalized Gauss sums* (`arXiv:1107.2470v1`, Bull. Korean Math. Soc. 49(2012), 1327-1334).

## Formalization Notes

None. Every definition, lemma, and theorem in Sections 1–2 of `arXiv:1107.2470v1` (`main.tex`) is formalized faithfully as stated, with Lemma 6 generalized to all primes $p$ and $n \in \mathbb{N}$ and Lemma 8 generalized by dropping the coprimality assumption $(u, mn) = 1$.

## Source & Attribution

- **Title**: *An identity on the $2m$-th power mean value of the generalized Gauss sums*
- **Author(s)**: Feng Liu, Quan-Hui Yang
- **Copyright**: Copyright © 2011 Feng Liu, Quan-Hui Yang (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1107.2470 (`arXiv:1107.2470v1`); Bull. Korean Math. Soc. 49(2012), 1327-1334
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, and theorem in Sections 1–2 of `arXiv:1107.2470v1` (`main.tex`) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero unproven conjecture hypotheses. The formalization proves all intermediate results from first principles (extending the cited literature lemmas in the paper, including the prime-power unit exponential sum evaluation and Chinese Remainder factorization of generalized Gauss sums) and verifies the main identities on concrete odd square-full moduli ($q = 9$ and $q = 225$ with $m = 2$, $n = 1$).

## Section-to-Module Mapping

| Source Location (`main.tex`) | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section 1 ($G(n; q)$ and $G(n, \chi; q)$) | [Defs.lean](Papers/arxiv_1107_2470/Defs.lean) | `classicalGaussSum`, `genGaussSum`, `_def`, `ZMod` and unit-group bridges |
| Section 1 & Section 2, Theorem 1 | [MainTheorem.lean](Papers/arxiv_1107_2470/MainTheorem.lean) | `sum_norm_genGaussSum_eq`, `sum_norm_genGaussSum_nine_witness`, `sum_norm_genGaussSum_twoTwoFive_witness` |
| Section 2 ($T_p(n, k, a)$) | [CharacterSums.lean](Papers/arxiv_1107_2470/CharacterSums.lean) | `tpSum`, `tpSum_def`, `ZMod` and unit-group bridges |
| Section 2, Lemma 1 | [CharacterSums.lean](Papers/arxiv_1107_2470/CharacterSums.lean) | `sum_legendreSym_sq_add_mul` |
| Section 2, Lemma 2 | [CharacterSums.lean](Papers/arxiv_1107_2470/CharacterSums.lean) | `tpSum_self_zero` |
| Section 2, Lemma 3 | [CharacterSums.lean](Papers/arxiv_1107_2470/CharacterSums.lean) | `tpSum_self_of_coprime` |
| Section 2, Lemma 4 (eq. (1)) | [CharacterSums.lean](Papers/arxiv_1107_2470/CharacterSums.lean) | `tpSum_eq` |
| Section 2, Lemma 5 | [Defs.lean](Papers/arxiv_1107_2470/Defs.lean) | `unitQuadExpSum`, `primePowUnitExpSum`, `existsUnique_decomp_of_exact_pow_dvd`, `primePowUnitExpSum_eq_zero_of_not_dvd`, `primePowUnitExpSum_eq_of_exact_pow_dvd`, `primePowUnitExpSum_eq_totient_of_dvd`, `primePowUnitExpSum_eq`, `primePowUnitExpSum_eq_ite` |
| Section 2, Lemma 6 | [CharacterSums.lean](Papers/arxiv_1107_2470/CharacterSums.lean) | `sum_one_modEq_eq`, `tpSum_zero_right` |
| Section 2, Lemma 7 | [Defs.lean](Papers/arxiv_1107_2470/Defs.lean) | `classicalGaussSum_one_sq` |
| Section 2, Lemma 8 | [Defs.lean](Papers/arxiv_1107_2470/Defs.lean) | `genGaussSum_chineseRemainderProd` (generalized to all coprime nonzero $m, n$ and $u \in \mathbb{Z}$), `genGaussSum_changeLevel_mul` |
| Section 2, Lemma 9 | [MainTheorem.lean](Papers/arxiv_1107_2470/MainTheorem.lean) | `sum_norm_genGaussSum_prime_pow` |
