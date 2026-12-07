# On the High Rank $\pi/3$ and $2\pi/3$-Congruent Number Elliptic Curves

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the high rank $\pi/3$ and $2\pi/3$-congruent number elliptic curves*
(`arXiv:1102.4291v2`, 2014-12-15) by Ali S. Janfada, Sajad Salami, Andrej Dujella, and
Juan C. Peral, organized under namespace `Papers.arxiv_1102_4291`.

## Source & Attribution

* **Title**: *On the high rank $\pi/3$ and $2\pi/3$-congruent number elliptic curves*
* **Paper Authors**: Ali S. Janfada, Sajad Salami, Andrej Dujella, and Juan C. Peral
* **Copyright**: Copyright © 2011–2014 Ali S. Janfada, Sajad Salami, Andrej Dujella, and
  Juan C. Peral, retained under the source license
* **Source**: https://arxiv.org/abs/1102.4291 — formalized from version `arXiv:1102.4291v2`
  (submitted 2011-02-21, revised 2014-12-15)
* **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`) —
  https://creativecommons.org/licenses/by/3.0/ (full legal code:
  https://creativecommons.org/licenses/by/3.0/legalcode)
* **Disclaimer of Warranties**: The original paper is provided on an "as-is" basis without
  representations, warranties, or conditions of any kind, and subject to the limitation of
  liability in Sections 5 and 6 of `CC BY 3.0`
  (https://creativecommons.org/licenses/by/3.0/legalcode).
* **Modifications / Adaptation Notice**: All Lean 4 modules under `Papers.arxiv_1102_4291` together
  with this `README.md` and `formalization.yaml` constitute an AI-generated formal mathematical
  adaptation of `arXiv:1102.4291v2` into Lean 4 (licensed under Apache-2.0). No endorsement by, or
  affiliation with, the original authors or copyright holders is implied.

## Scope

* **Formalized version**: `arXiv:1102.4291v2` (all sections: Sections 1–4, Theorem 2.1, Lemma 2.2,
  Eq. (2.1), Table 1, Sections 3.1–3.3, Eq. (3.1), and Sections 4.1–4.3 / Tables 2–6).
* **Theorem coverage and dependencies**:
  - **Section 2**: Fujiwara's criterion (Theorem 2.1, `fujiwara_criterion`,
    `isThetaCongruent_iff_mordellWeilRank_pos`, and `torsion_eq_two_torsion_of_ne` in
    `Criteria.lean`) proves part (i), the exclusions of torsion orders $3$ and $4$, the sharp
    exceptions $n \in \{1, 2, 3, 6\}$, and the Mazur-conditional reduction
    `torsion_eq_two_torsion_of_ne_of_isMazurTorsionGroup` unconditionally under standard Lean
    axioms, and proves part (ii) unconditionally via the `PaperLib` megatheorem
    `PaperLib.AlgebraicGeometry.AbelianVariety.mazur_torsion` (Mazur's rational torsion theorem
    over $\mathbb{Q}$) to rule out prime torsion orders $5$ and $7$. Kan's parametrization
    (Lemma 2.2 and Eq. (2.1)), Yoshida's local and global root-number formulas (Table 1),
    Mestre's conditional upper-bound formula $M(\lambda, E)$ (`frobeniusPowerSum`, `mestreTestF`,
    `mestreTestF_bounds`, `mestreConstM`, `mestreUpperBound`), and the BSD analytic-rank comparison
    are formalized directly under standard Lean axioms.
  - **Section 3**: Quadratic twist identities (§3.1), the $3$-parameter rank-$\ge 1$ family
    $E_1(b, u, w)$ over $\mathbb{Q}(b, u, w)$ (§3.2.1), the $1$-parameter rank-$\ge 2$ family
    $E_2(u)$ over $\mathbb{Q}(u)$ and its specialization at $u = 4127/10004$ to the rank-$7$
    parameter (§3.2.2), the $1$-parameter rank-$\ge 3$ family $E_3(w)$ over $\mathbb{Q}(w)$ with
    specialization at $w = 10$ ($n = 221$) and sign changes yielding infinitely many $2\pi/3$ and
    $\pi/3$ twists (§3.2.3), and the Section 3.3 quartic Eq. (3.1), its explicit birational
    equivalence with $E_Q : Y^2 = X^3 + X^2 - 17220X - 352800$, an unconditional rank-$\ge 2$
    proof for $E_Q(\mathbb{Q})$ yielding infinitely many rational solutions to Eq. (3.1), and the
    rank-$\ge 4$ specialization at $(w, z) = (8, -342)$ ($n = 226226$) are all proved
    unconditionally under standard Lean axioms.
  - **Section 4**: All ten explicit high-rank curves across Sections 4.2 and 4.3 (ranks
    $k = 3, 4, 5, 6, 7$ for $\theta = \pi/3$ and ranks $k = 3, 4, 5, 6, 7$ for
    $\theta = 2\pi/3$, including the rank-$7$ $2\pi/3$ curve $n = 12748697412909916241$) are proved
    unconditionally under standard Lean axioms to have squarefree $n$, valid rational points on
    $E_{n,\theta}(\mathbb{Q})$ that are $\mathbb{Z}$-linearly independent of infinite order, and
    $k \le r_\theta(n) \le s_\theta(n)$ via explicit $2$-descent Kummer matrices over
    $\mathbb{Z}/2\mathbb{Z}$ (with exact halving witnesses for $P_5 + P_6$ and $P_4 - P_5 + P_7$ on
    the rank-$7$ $2\pi/3$ curve).
* **Boundary with external computational tables**: External computer-search outputs reported in
  Section 4 (`mwrank`, `PARI/GP`, and `SAGE` `lcalc`)—namely exact matching upper bounds
  $r_\theta(n) \le k$, numerical analytic ranks, Tables 2, 3, and 5's census statistics up to
  $n \le 5 \times 10^6$, and smallest-$n$ minimality assertions (several noted as conditional on
  BSD or GRH in the paper)—are external computational reports outside the scope of the formal
  proofs.

## Axioms

All modules except the unconditional Theorem 2.1(ii) statements in `Criteria.lean` depend only on
the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The unconditional
Theorem 2.1(ii) declarations (`torsion_eq_two_torsion_of_ne`,
`isThetaCongruent_iff_mordellWeilRank_pos`, and `fujiwara_criterion`) additionally use one
canonical `PaperLib` megatheorem:

* `PaperLib.AlgebraicGeometry.AbelianVariety.mazur_torsion` (Mazur's rational torsion theorem over
  $\mathbb{Q}$), invoked solely to rule out prime torsion orders $5$ and $7$ on $E_{n,\theta}$;
  the reduction `torsion_eq_two_torsion_of_ne_of_isMazurTorsionGroup` taking
  `PaperLib.AlgebraicGeometry.AbelianVariety.IsMazurTorsionGroup` explicitly is proved under
  standard Lean axioms.

## Formalization Notes

The notes below record four minor definitional and typographical details observed while formalizing
`arXiv:1102.4291v2`, together with the conventions adopted in Lean:

1. **Section 1 prose definition of $\theta$-congruent numbers** (`main.tex`, lines 138–143): The
   prose writes $r, s \in \mathbb{Q}$ where coprime integers $0 \le |s| < r$ with $\gcd(r, s) = 1$
   are intended, and omits the clause that the rational-sided triangle has included angle $\theta$.
   Without the angle condition, the Heron triangle $(17/6, 5/3, 3/2)$ has area $1$ at
   $\theta = \pi/2$ even though $n = 1$ is not a congruent number
   (`counterexample_angleFree_piDivTwo_one` in `Counterexamples.lean`). The formalization follows
   Fujiwara's standard definition (`IsRationalCosine` and `IsThetaCongruent` in `Defs.lean`),
   including the law-of-cosines condition $c^2 = a^2 + b^2 - 2(s/r)ab$.
2. **Section 2, Table 1 ($\pi/3$ root-number column)** (`main.tex`, lines 234–245): Table 1
   correctly records Yoshida's residue-class conditions for $w(E_{n, 2\pi/3})$ modulo $24$, but its
   $\pi/3$ column prints the negated $2\pi/3$ signs rather than Yoshida's $\pi/3$ classes (for
   example, $n = 1$ has Yoshida root number $w(E_{1, \pi/3}) = +1$ whereas Table 1 prints $-1$, and
   the Table 4 rank-$3$ curve $n = 646 \equiv 22 \pmod{24}$ has $w(E_{646, \pi/3}) = -1$ whereas
   Table 1 prints $+1$; see `table1_piDivThree_column_mismatch` in `Counterexamples.lean`). The
   formalization implements Yoshida's exact local-product root numbers for both angles
   (`yoshidaRootNumberTwoPiDivThree`, `yoshidaRootNumberPiDivThree`, and their local-factor
   identities in `Defs.lean`).
3. **Section 3.3 equation typography** (`main.tex`, line 385): The displayed curve equation prints
   $B_{3r} x$ once for $B_3 x$ (Section 3.2.3, line 358, and Section 3.3, line 399, write $B_3 x$).
   The formalization uses `family3Curve w : y^2 = x^3 + A_3 x^2 + B_3 x`.
4. **Section 4.3 parameter typography** (`main.tex`, lines 604 and 674): Section 4.3's prose
   writes $n = 211$ once where Table 6 and Section 3.2.3 give $n = 221$; and Table 6 prints
   $n = 4562490669$ (with an extra trailing digit `9`) alongside the coefficients and six rational
   points of $E_{456249066, 2\pi/3}$ (matching Section 4.3's prose at line 617; see
   `counterexample_rank6_twoPiDivThree_parameter` in `Counterexamples.lean`). The formalization
   verifies the rank-$3$ and rank-$6$ curves at their intended squarefree parameters $n = 221$ and
   $n = 456249066$.

## Module Layout & Source Correspondence

All declarations reside in `namespace Papers.arxiv_1102_4291`:

| Module | Paper sections (`arXiv:1102.4291v2`) | Principal declarations |
|:--- |:--- |:--- |
| `Defs.lean` | Sections 1–2, Table 1, Section 4.1 | `IsRationalCosine`, `IsThetaCongruent`, `curveInt`, `curve`, `mordellWeilRank`, `selmerRank`, `mordellWeilRank_le_selmerRank`, `yoshidaRootNumberTwoPiDivThree`, `yoshidaRootNumberPiDivThree`, `frobeniusPowerSum`, `mestreTestF`, `mestreUpperBound`, `mestreNagaoSum`, `analyticOrderNatAt_eq_mordellWeilRank_of_bsd` |
| `Criteria.lean` | Section 2 (Theorem 2.1, Lemma 2.2, Eq. (2.1)) | `isThetaCongruent_piDivTwo_iff`, `torsion_eq_two_torsion_of_ne`, `isThetaCongruent_iff_mordellWeilRank_pos`, `fujiwara_criterion`, `kanPoly`, `sqfreePartNat`, `isThetaCongruent_iff_exists_sqfreeCore`, `isThetaCongruent_iff_exists_coprime_sq_mul` |
| `TwoDescentBound.lean` | Sections 3–4 ($2$-descent framework) | `card_range_μ_curve`, `zeroSignChar`, `posSignChar`, `zeroPrimeChar`, `posPrimeChar`, `rank_and_linearIndependent_of_zmod2_matrix`, `rank_and_linearIndependent_of_fullTwoTorsion` |
| `ParametricFamilies.lean` | Sections 3.1–3.2, Section 4.3 ($u = 4127/10004$) | `curve_eq_quadraticTwistOf`, `curve_twoPiDivThree_eq_quadraticTwist_piDivThree`, `twistCurve`, `ratFuncSpecializeHom`, `family1Curve`, `family1_generic_rank_ge_one`, `family2Curve`, `family2_generic_rank_ge_two`, `family2Param_at_rank7`, `family3Curve`, `rank_bound_family3_at_10`, `family3_generic_rank_ge_three`, `family3Param_pos_of_gt_five`, `family3Param_neg_of_Ioo` |
| `QuarticSubfamily.lean` | Section 3.3 (Eq. (3.1), $E_Q$, rank $\ge 4$) | `quarticPoly`, `family3_fourthPoint_equation`, `quarticEllipticCurve`, `quarticToElliptic`, `ellipticToQuartic`, `quartic_birational_generators`, `rank_bound_quarticEllipticCurve`, `infinite_quartic_solutions`, `rank_bound_family3_at_8` |
| `PiDivThreeCurves.lean` | Section 4.2, Table 4 ($\theta = \pi/3$, ranks $3$–$7$) | `rank_bound_piDivThree_646`, `rank_bound_piDivThree_172081`, `rank_bound_piDivThree_221746`, `rank_bound_piDivThree_11229594411`, `rank_bound_piDivThree_365803464586`, `exists_piDivThree_highRank_curves` |
| `TwoPiDivThreeCurves.lean` | Section 4.3, Table 6 ($\theta = 2\pi/3$, ranks $3$–$6$) | `rank_bound_twoPiDivThree_221`, `rank_bound_twoPiDivThree_12710`, `rank_bound_twoPiDivThree_16470069`, `rank_bound_twoPiDivThree_456249066` |
| `TwoPiDivThreeRankSeven.lean` | Section 4.3 ($\theta = 2\pi/3$, rank $7$) | `squarefree_twoPiDivThree_12748697412909916241`, `equation_curve_twoPiDivThree_12748697412909916241`, `twoPiDivThreePoints12748697412909916241`, `rank_bound_twoPiDivThree_12748697412909916241`, `exists_twoPiDivThree_highRank_curves` |
| `Counterexamples.lean` | Sections 1, 2 (Table 1), 4.3 (Table 6) | `not_isThetaCongruent_piDivTwo_one`, `counterexample_angleFree_piDivTwo_one`, `table1_piDivThree_column_mismatch`, `counterexample_rank6_twoPiDivThree_parameter` |
