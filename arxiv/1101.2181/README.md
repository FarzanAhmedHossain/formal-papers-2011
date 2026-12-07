# Classification of 5-Dimensional MD-Algebras Having Non-Commutative Derived Ideals

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Le Anh Vu, Ha Van Hieu, and Tran Thi Hieu Nghia, *Classification of 5-Dimensional MD-Algebras Having Non-Commutative Derived Ideals*, `arXiv:1101.2181v2` (`https://arxiv.org/abs/1101.2181`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Classification of 5-Dimensional MD-Algebras Having Non-Commutative Derived Ideals*
- **Author(s)**: Le Anh Vu, Ha Van Hieu, Tran Thi Hieu Nghia
- **Copyright**: Copyright © 2011 Le Anh Vu, Ha Van Hieu, Tran Thi Hieu Nghia (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1101.2181 (`arXiv:1101.2181v2`); arXiv math.RT (2011)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, proposition, lemma, and theorem in Sections 1 and 2 of `arXiv:1101.2181v2` is formalized inside `namespace Papers.arxiv_1101_2181` on canonical `Mathlib`, `TauCeti`, and `PaperLib` Lie-algebra and Lie-group carriers (`LieRing`, `LieAlgebra`, `LieIdeal`, `LieAlgebra.IsSolvable`, `LieAlgebra.derivedSeries`, `LieGroup`, `Group.IsSolvable`, `GroupLieAlgebra`, `TauCeti.Lie.coadjointRepresentation`, `Module.Dual.kirillovForm`, `TauCeti.lieAnnihilator`, `LieAlgebra.functionalIndex`, `LieAlgebra.Diamond`, and `LieAlgebra.AbelianLie`). All results depend only on standard Lean axioms, with zero custom axioms, megatheorems, or open-conjecture hypotheses.

The concluding remark (`main.tex:582-583`) informally recalls Lie's third theorem for simply connected real Lie groups and outlines follow-up research on K-orbit foliations and group $C^*$-algebras; the classification of 5-dimensional MD-algebras with non-commutative derived ideals up to Lie algebra isomorphism (Theorem 2.2.1) and all supporting Lie-group and Lie-algebra results in Sections 1–2 are formalized in full.

## Module Map

- `Papers/arxiv_1101_2181.lean` — Top-level umbrella re-exporting all modules of the formalization.
- `Papers/arxiv_1101_2181/KirillovOrbit.lean` — Subsection 1.1: $4 \times 4$ skew-symmetric Pfaffian determinant identity, `kirillovRank`, smooth coadjoint orbits `coadjointOrbit` and `coadjointOrbitMap`, geometric orbit dimension `coadjointOrbitDim`, Proposition 1.1.3 (`ker_kirillovForm_eq_map_lieSubalgebraOfSubgroup_stabilizer`, `coadjointOrbitDim_eq_finrank_sub_stabilizer`, `coadjointOrbitDim_eq_kirillovRank`), evenness of coadjoint orbit dimensions, and the Lie-group-to-Lie-algebra solvability bridge (`isSolvable_groupLieAlgebra_of_isSolvable`).
- `Papers/arxiv_1101_2181/MDAlgebra.lean` — Subsection 1.2: `maxKirillovRank`, `IsMDGroup`, `IsMDnGroup`, `IsMDAlgebra`, `IsMDnAlgebra` (Definition 1.2.1), commutativity of the second derived ideal $L^2 = [[L, L], [L, L]]$ (Proposition 1.2.2, `isLieAbelian_derivedSeries_two_of_isMDAlgebra`), the maximal K-orbit dimension criterion for functionals non-vanishing on $L^1 = [L, L]$ (Proposition 1.2.3, `kirillovRank_eq_maxKirillovRank_of_mem_derivedSeries_one` and `coadjointOrbitDim_eq_maxKirillovRank_of_mem_derivedSeries_one`), direct-product closure, Lie-algebra decomposability (`IsDecomposable`, `IsIndecomposable`), and non-abelian witnesses (`TauCeti.heisenberg ℝ` and `EngelGroup`).
- `Papers/arxiv_1101_2181/GeneralResults.lean` — Subsection 2.1: adapted flag bases, non-existence of MD-algebras with nontrivial second derived ideal of codimension $1$ in $L^1$ (Lemmas 2.1.2–2.1.4 and Theorem 2.1.1, `not_isMDAlgebra_of_finrank_derivedSeries_two_eq_pred`), and the commutativity characterization for $\mathrm{MD}n$-algebras ($n \ge 5$) with $(n-1)$-dimensional derived ideal (Lemmas 2.1.6–2.1.7 and Theorem 2.1.5, `isMDnAlgebra_iff_isLieAbelian_derivedSeries_one`).
- `Papers/arxiv_1101_2181/ClassificationLemmas.lean` — Subsection 2.2 prerequisites and canonical models: trace vanishing of $\mathrm{ad}_Z|_{L^1}$ for $Z \in L^1$ (Lemma 2.2.2, `trace_adOnDerivedOne_eq_zero`), commutativity of $2$-dimensional derived ideals (Lemma 2.2.3, `isLieAbelian_derivedSeries_one_of_finrank_eq_two`), the canonical $5$-dimensional indecomposable $\mathrm{MD}5$-algebra `CanonicalMD5Algebra` with non-commutative derived ideal, and the $4$-dimensional diamond $\mathrm{MD}4$ witness `LieAlgebra.Diamond ℝ` together with the decomposable $\mathrm{MD}5$-algebra witness `LieAlgebra.Diamond ℝ × LieAlgebra.AbelianLie ℝ`.
- `Papers/arxiv_1101_2181/ClassificationReduction.lean` — Subsection 2.2 Theorem 2.2.1 structural reduction: decomposable splitting into MD-algebra ideals of dimension at most $4$, derived-series dimension reduction ($\dim L^1 = 3$, $\dim L^2 = 1$), and adapted basis normalizations with Jacobi commutator relations.
- `Papers/arxiv_1101_2181/Classification.lean` — Subsection 2.2 main classification (Theorem 2.2.1): Jacobi/Pfaffian case elimination (Cases 1–3), existence of the canonical adapted basis and $\mathrm{ad}|_{L^1}$ matrices in the indecomposable case, and uniqueness up to Lie algebra isomorphism (`CanonicalMD5Algebra`).

## Formalization Notes

- **Paper**: Le Anh Vu, Ha Van Hieu, and Tran Thi Hieu Nghia, *Classification of 5-Dimensional MD-Algebras Having Non-Commutative Derived Ideals*, `arXiv:1101.2181v2` (`https://arxiv.org/abs/1101.2181`).
