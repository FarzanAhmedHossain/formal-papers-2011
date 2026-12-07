# Extension of Maps on the Unit Sphere of an Inner Product Space (`arXiv:1109.2866v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jose Edson Sampaio, *"Extensão de aplicações na esfera de um espaço vetorial com produto interno"* (`arXiv:1109.2866v2`, written in Portuguese; formalized in English Lean 4 with 1-to-1 correspondence to the compiled source numbering).

## Source & Attribution

- **Title**: *Extensão de aplicações na esfera de um espaço vetorial com produto interno*
- **Author(s)**: Jose Edson Sampaio (Instituto Federal de Educação, Ciência e Tecnologia do Ceará)
- **Source**: https://arxiv.org/abs/1109.2866 (`arXiv:1109.2866v2`, submitted 2011-09-13, updated 2011-09-16)
- **Copyright**: Copyright © 2011 Jose Edson Sampaio, retained under the Creative Commons Attribution 3.0 Unported license.
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`, https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided on an "as-is" basis without warranties or conditions of any kind (see Sections 5–6 of https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1109_2866/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the `arXiv:1109.2866v2` preprint, translating the mathematical definitions, statements, and proofs into machine-checked Lean 4. No endorsement by or affiliation with the original author is implied.

## Axioms

All theorems in this formalization are completely proved with zero `sorry`s and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom `axiom` declarations.

## Formalization Notes

- **Real inner product spaces (`Lema 1.2` / Lemma 1.2, TeX label `pres_dist_1`, `Isometry_in_sphere.tex:81-97`; `Teorema 2.1` / Theorem 2.1, TeX label `teo_principal`, `Isometry_in_sphere.tex:102-127`)**: Matching the paper's real polarization and `λ ∈ ℝ` proofs (`Isometry_in_sphere.tex:87-96, 115-116`), origin-fixing distance-preserving maps (`Papers.arxiv_1109_2866.isLinearIsometry_of_norm_sub_eq_of_map_zero`) and radial extensions of inner-product-preserving sphere maps (`Papers.arxiv_1109_2866.exists_isLinearIsometry_restrict_eq` and `Papers.arxiv_1109_2866.exists_unique_linearIsometry_unitSphereMap_eq`) are formalized over arbitrary real inner product spaces (`ℝ`) without assuming finite dimensionality, separability, completeness, or surjectivity. An explicit unilateral right-shift witness on `ℓ²(ℕ, ℝ)` (`Papers.arxiv_1109_2866.exists_not_surjective_preservesInner_unitSphere_l2`) illustrates the infinite-dimensional non-surjective regime, and complex conjugation on `ℂ` (`Papers.arxiv_1109_2866.not_isLinearIsometry_complex_conj`) confirms that restriction to real scalars in `Lema 1.2` / Lemma 1.2 is sharp.
- **Differentiable local isometries on positive-dimensional spheres (`Lema 1.1` / Lemma 1.1, TeX label `pres_angulo`, `Isometry_in_sphere.tex:73-79`; `Corolário 2.2` / Corollary 2.2, `Isometry_in_sphere.tex:129-134`)**: Following the paper's convention (`ℕ = {1, 2, ...}` and connectedness of `Sⁿ` for intrinsic spherical distance), positive sphere dimension `1 ≤ n` is stated explicitly in `Papers.arxiv_1109_2866.preservesInner_of_mfderiv_inner_eq`, `Papers.arxiv_1109_2866.preservesInner_of_mfderiv_inner_eq_of_finrank`, and `Papers.arxiv_1109_2866.exists_orthogonalGroup_unitSphereEquiv_eq`. Both results are proved under plain manifold differentiability (`MDifferentiable (𝓡 n) (𝓡 n) φ`, without requiring `C¹` or `C^∞` regularity), and boundary witnesses on `S⁰` (`n = 0`, `Papers.arxiv_1109_2866.exists_mdifferentiable_sphere_zero_mfderiv_inner_eq_not_preservesInner` and `Papers.arxiv_1109_2866.exists_mdifferentiable_sphere_zero_not_exists_orthogonalGroup`) confirm that `1 ≤ n` cannot be omitted when `n : ℕ` includes `0`.

## Source Correspondence

| Compiled TeX item (Portuguese / English) | TeX label | Source span | Lean 4 declaration(s) |
| :--- | :--- | :--- | :--- |
| `Definição 1.1` / Definition 1.1 | — | `Isometry_in_sphere.tex:63-65` | `Papers.arxiv_1109_2866.IsLinearIsometry`, `Papers.arxiv_1109_2866.linearMap_isLinearIsometry_iff` |
| `Definição 1.2` / Definition 1.2 | — | `Isometry_in_sphere.tex:66-68` | `Papers.arxiv_1109_2866.PreservesInner` |
| `Definição 1.3` / Definition 1.3 | — | `Isometry_in_sphere.tex:69-71` | `Metric.sphere` (`Metric.sphere (0 : E) 1`) |
| `Lema 1.1` / Lemma 1.1 | `pres_angulo` | `Isometry_in_sphere.tex:73-79` | `Papers.arxiv_1109_2866.preservesInner_of_mfderiv_inner_eq`, `Papers.arxiv_1109_2866.preservesInner_of_mfderiv_inner_eq_of_finrank` |
| `Lema 1.2` / Lemma 1.2 | `pres_dist_1` | `Isometry_in_sphere.tex:81-97` | `Papers.arxiv_1109_2866.isLinearIsometry_of_norm_sub_eq_of_map_zero`, `Papers.arxiv_1109_2866.isLinearIsometry_of_norm_sub_eq_of_map_zero_between` |
| `Teorema 2.1` / Theorem 2.1 | `teo_principal` | `Isometry_in_sphere.tex:102-127` | `Papers.arxiv_1109_2866.exists_isLinearIsometry_restrict_eq`, `Papers.arxiv_1109_2866.exists_unique_isLinearIsometry_restrict_eq`, `Papers.arxiv_1109_2866.exists_linearIsometry_unitSphereMap_eq`, `Papers.arxiv_1109_2866.exists_unique_linearIsometry_unitSphereMap_eq`, `Papers.arxiv_1109_2866.radialSphereExtension` |
| `Corolário 2.2` / Corollary 2.2 | — | `Isometry_in_sphere.tex:129-134` | `Papers.arxiv_1109_2866.exists_orthogonalGroup_unitSphereEquiv_eq`, `Papers.arxiv_1109_2866.exists_unique_orthogonalGroup_unitSphereEquiv_eq`, `Papers.arxiv_1109_2866.exists_mem_orthogonalGroup_toEuclideanLin_eq`, `Papers.arxiv_1109_2866.exists_unique_linearIsometryEquiv_unitSphereEquiv_eq_of_mfderiv_inner_eq` |

## Module Structure

- `Papers/arxiv_1109_2866/Defs.lean` — **Section 1, `Definição 1.1–1.3` / Definitions 1.1–1.3** (`Isometry_in_sphere.tex:63-71`):
  - `Papers.arxiv_1109_2866.IsLinearIsometry` and `Papers.arxiv_1109_2866.linearMap_isLinearIsometry_iff`: unbundled and linear-map characterizations of linear isometries (`‖F x - F y‖ = ‖x - y‖`), bridged to Mathlib's `E →ₗᵢ[𝕜] F`.
  - `Papers.arxiv_1109_2866.PreservesInner`: inner-product preservation `⟪F x, F y⟫ = ⟪x, y⟫` for maps `F : A → B` between subsets `A ⊆ E` and `B ⊆ F`, specialized to Mathlib's unit sphere `Metric.sphere (0 : E) 1`.
- `Papers/arxiv_1109_2866/SphereLocalIsometry.lean` — **Section 1, `Lema 1.1` / Lemma 1.1** (TeX label `pres_angulo`, `Isometry_in_sphere.tex:73-79`):
  - `Papers.arxiv_1109_2866.isometry_of_surjective_of_dist_le_of_compactSpace`: Freudenthal–Hurewicz rigidity for surjective `1`-Lipschitz self-maps of compact metric spaces.
  - `Papers.arxiv_1109_2866.preservesInner_of_mfderiv_inner_eq_of_finrank` and `Papers.arxiv_1109_2866.preservesInner_of_mfderiv_inner_eq`: every differentiable self-map of `Sⁿ` (`1 ≤ n`) whose differential preserves the round inner product preserves the ambient inner product globally.
  - `Papers.arxiv_1109_2866.exists_mdifferentiable_sphere_zero_mfderiv_inner_eq_not_preservesInner`: `n = 0` boundary sharpness witness on `S⁰`.
- `Papers/arxiv_1109_2866/LinearExtension.lean` — **Section 1, `Lema 1.2` / Lemma 1.2** (TeX label `pres_dist_1`, `Isometry_in_sphere.tex:81-97`) & **Section 2, `Teorema 2.1` / Theorem 2.1** (TeX label `teo_principal`, `Isometry_in_sphere.tex:102-127`):
  - `Papers.arxiv_1109_2866.isLinearIsometry_of_norm_sub_eq_of_map_zero`: every origin-fixing distance-preserving self-map of a real inner product space is a linear isometry.
  - `Papers.arxiv_1109_2866.radialSphereExtension` and `Papers.arxiv_1109_2866.radialSphereLinearIsometry`: the explicit radial extension `F(0) = 0`, `F(x) = ‖x‖ φ(x / ‖x‖)`.
  - `Papers.arxiv_1109_2866.exists_isLinearIsometry_restrict_eq` and `Papers.arxiv_1109_2866.exists_unique_linearIsometry_unitSphereMap_eq`: existence and uniqueness of the linear isometric extension from `S_E` to `E`, together with the infinite-dimensional unilateral right-shift witness on `ℓ²(ℕ, ℝ)`.
- `Papers/arxiv_1109_2866/OrthogonalExtension.lean` — **Section 2, `Corolário 2.2` / Corollary 2.2** (`Isometry_in_sphere.tex:129-134`):
  - `Papers.arxiv_1109_2866.exists_orthogonalGroup_unitSphereEquiv_eq`, `Papers.arxiv_1109_2866.exists_unique_orthogonalGroup_unitSphereEquiv_eq`, and `Papers.arxiv_1109_2866.exists_mem_orthogonalGroup_toEuclideanLin_eq`: unique extension of differentiable tangentially inner-product-preserving self-maps of `Sⁿ` (`1 ≤ n`) to `O(n + 1)` (`Matrix.orthogonalGroup (Fin (n + 1)) ℝ`), together with bidirectional characterization and a non-identity, non-antipodal witness on `S²`.
