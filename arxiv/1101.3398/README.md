# Formalization of `arXiv:1101.3398v1` (Wenping Ma, 2011)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wenping Ma, *New Quadriphase Sequences families with Larger Linear Span and
Size* (`arXiv:1101.3398v1`, compiled source: `main.tex`).

## Source & Attribution

- **Title**: *New Quadriphase Sequences families with Larger Linear Span and Size*
- **Author(s)**: Wenping Ma
- **Copyright**: Copyright © 2011 Wenping Ma (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1101.3398 (`arXiv:1101.3398v1`); arXiv cs.IT (2011)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0)
  (https://creativecommons.org/licenses/by/3.0/, legal code:
  https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of
  CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are
  an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_1101_3398` and are verified unconditionally
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib` and
canonical `PaperLib` carriers (`PaperLib.RingTheory.WittVector.Truncated`), with zero extra
axioms.

- **Full coverage of all mathematical results**: Every compiled definition, lemma, and theorem of
  `main.tex` is formalized and proved:
  - Galois ring `GR(4, n)` (`TruncatedWittVector 2 2 (GaloisField 2 n)`), `2`-adic Teichmüller
    representation `(1)`, unit-group decomposition `G_A ⊗ G_C`, primitive Teichmüller generator
    `teichmullerGen`, Frobenius `frobeniusEnd`, traces (`grTrace`, `grAbsTrace`), `P(x)`, and
    polarization identity `(2)` (`GaloisRingBase.lean`, `GaloisRing.lean`).
  - Basic primitive polynomials over `ZMod 4`, quotient representation
    `(ZMod 4)[X] ⧸ Ideal.span {f} ≃+* GR4 n` (`exists_isBasicPrimitive_quotientEquiv_GR4`), and
    equivalence between `IsCharacteristicPoly` / `linearSpan` and shortest periodic LFSR
    recurrences over `ZMod 4` (`GaloisRingQuotient.lean`).
  - Quadriphase periodic correlation `R_{a,b}(τ)` and `R_max` (`Correlation.lean`).
  - Family `ℒ`, Definition 1, Lemma 1 (`2^{ρ n} + 1` cyclically distinct sequences), Equations
    `(6)`–`(8)`, and Theorem 1 (`FamilyL.lean`).
  - Section 2.3 trace-sum linear span (`linearSpan_grAbsTrace_add_sum_partialTrace`) and Theorem 2
    `(1)` and `(2)` (both odd and even `m ≥ 2`, exact parameter and sequence counts
    `familyL_linearSpan_count` / `card_familyL_seq_with_linearSpan_pattern`, plus top-sequence span)
    (`LinearSpan.lean`, `CyclotomicDegrees.lean`, `Theorem2LinearSpan.lean`,
    `Theorem2OddEven.lean`).
  - Family `𝒱` (`m = 2l`, `ρ = 1`), cyclic distinctness, family size `2^n + 1`, and Theorem 3
    (`Varsigma.lean`, `FamilyV.lean`).
  - Family `𝒲` (period `2(2^n - 1)`, valid half-sets `IsValidHalfSet`), cyclic distinctness,
    family size `2^n`, and Theorem 4 `(1)`–`(4)` (`FamilyW.lean`).
  - Theorem 5 `(1)` and `(2)` (`LS(u_i) = n(n+e)/(2e)` and `LS(v_i) = n(n+e)/(2e) + 2`,
    `Theorem5Setup.lean`, `Theorem5LinearSpan.lean`).
- **Open problem & prose sections**: The open problem posed after Eq. `(8)` (`main.tex:321–323`) is
  explicitly an open research question rather than a proved claim, and Sections 5–6 (`Conclusions`
  and `Acknowledgment`, `main.tex:583–599`) contain prose commentary only.
- **Intended-domain non-vacuity**: `exists_validHalfSet_nonzero` and
  `intendedDomain_nonvacuous_witness` (`Errata.lean`) verify that all standing hypotheses hold
  jointly on a concrete non-degenerate instance `(e, m, l, ρ) = (2, 2, 1, 1)` (`0 ∉ G`).

## Formalization Notes

Four literal statement precision issues in `main.tex`
(`arXiv:1101.3398v1`) were identified during formalization (all repairable by sharp statement
fixes). For each item, `Errata.lean` proves a counterexample/witness on the intended parameter
domain under standard Lean axioms, while the sharp corrected statements are proved unconditionally
in the main modules:

1. **Theorem 2 `(1)`: Index Set `A` Lower Bound and `B` Cancellation Condition**
   (`main.tex:343–354` vs. proof at `main.tex:370`, `arXiv:1101.3398v1`):
   - The partition $\Delta = \{1, \dots, \rho - 1\} = A \cup B$ writes
     $A = \{ke + r : 1 \le k \le \lfloor (\rho - 1)/e \rfloor,\; 0 < r < e\}$, starting $k$ at
     $1$ rather than $0$. When $\rho - 1 < e$ (e.g., `e = 2, m = 3, ρ = 2`), starting at $k = 1$
     gives $A_{\mathrm{lit}} = \emptyset$, omitting $1 \in \{1, \dots, \rho - 1\} \setminus B$ and
     falsifying $\Delta = A \cup B$ (`Papers.arxiv_1101_3398.erratum_theorem2_literal_A_empty`).
   - The statement counts sequences where $l$ coordinates $\lambda_i$ ($i \in B$) equal
     $\overline{\lambda}$ (`main.tex:349–352`), whereas the proof (`main.tex:370`) uses the actual
     cancellation condition $\lambda_i = \overline{\lambda}^{2^i + 1}$. Since
     $\overline{\lambda} \in \mathrm{GF}(2^e) \setminus \{0, 1\}$, for $i = ke \in B$ we have
     $\overline{\lambda}^{2^i + 1} = \overline{\lambda}^2 \neq \overline{\lambda}$. At
     `(e, m, ρ) = (2, 5, 3)` (`n = 10`, `B = {2}`, `lam = α ^ 341`, `p = (0, ![1, lam])`), the
     literal statement gives `l_lit = 1` and predicts `30`, whereas actual linear span is
     `40 ≠ 30` (`Papers.arxiv_1101_3398.erratum_theorem2_literal_B_condition`).
   - *Resolution*: `indexSetA` includes $k = 0$ (all $i \in [1, \rho)$ not divisible by $e$), and
     `familyL_linearSpan` / `familyL_linearSpan_count` (`Theorem2OddEven.lean`,
     `Theorem2LinearSpan.lean`) use the proof's condition $\lambda_k = \overline{\lambda}^{1 + 2^k}$
     for all $m \ge 2$ (both odd and even).

2. **Theorem 3: Half-Integer Exponent `(n + e)/2` When `e` Is Odd**
   (`main.tex:471–476`, `arXiv:1101.3398v1`):
   - For even $m = 2l$ and $\rho = 1$, Theorem 3 writes the nontrivial cross-correlations of Family
     $\mathcal{V}$ as $\{-1,\; -1 \pm 2^{n/2},\; -1 \pm 2^{n/2}\omega,\; -1 \pm 2^{(n+e)/2},\; -1 \pm 2^{(n+e)/2}\omega\}$
     without assuming $e$ is even. When $e \ge 3$ is odd, $n + e = 2k + 1$ ($k = \lfloor (n+e)/2 \rfloor$)
     is odd, so nonzero Case `(2)` values of $\varsigma(\gamma_1, \gamma_2, \delta)$ take the four
     diagonal forms $2^k(\pm 1 \pm \omega)$ outside the axes $\mathbb{R} \cup i\mathbb{R}$,
     whereas every literal listed value satisfies $(z + 1) \in \mathbb{R} \cup i\mathbb{R}$
     (`Papers.arxiv_1101_3398.erratum_theorem3_odd_e_half_exponent`, witness at
     `(e, l, n) = (3, 1, 6)` in `Papers.arxiv_1101_3398.erratum_theorem3_odd_e_witness`).
   - *Resolution*: `familyV_nontrivial_corr_mem` (`FamilyV.lean`) handles both parities of `e`
     (including $-1 + 2^{\lfloor (n+e)/2 \rfloor}(\pm 1 \pm \omega)$ for odd `e`), while
     `familyV_nontrivial_corr_mem_of_even` recovers the exact 9-element set whenever `Even e`.

3. **Theorem 4 `(3)(c)` and `(4)(c)`: Omitted Value `0` in Cross-Correlation `R_{u_i, v_j}(τ)`**
   (`main.tex:528–541`, `arXiv:1101.3398v1`):
   - For both odd nontrivial shifts $\tau = 2\tau_0 + 1 \neq 2^n - 1$ (`3(c)`) and even nontrivial
     shifts $\tau = 2\tau_0 \neq 0$ (`4(c)`), Theorem 4 states
     $R_{u_i, v_j}(\tau) \in \{\pm 2^{n/2+1}\omega,\; \pm 2^{(n+e)/2+1}\omega\}$, omitting $0$.
     By Parseval's identity (`varsigma_normSq_sum_eq`), in Case `(2)` only $2^{n-e} < 2^{n-1}$
     values $\gamma_1 \in \mathrm{GF}(2^n)$ have $\varsigma(\gamma_1, \gamma_2, \delta) \neq 0$,
     forcing every valid half-set $G$ of size $2^{n-1}$ to contain $\eta_1 \in G$ with
     $\varsigma(\eta_1, \gamma_2, \delta) = 0$ and hence $R_{u_{\eta_1}, v_{\eta_2}}(\tau) = 0$
     (`Papers.arxiv_1101_3398.erratum_theorem4_cross_corr_zero_occurs`, witness at
     `(e, l, n) = (2, 1, 4)` in `Papers.arxiv_1101_3398.erratum_theorem4_cross_corr_zero_witness`).
   - *Resolution*: `familyW_corr_oddShift_mem` and `familyW_corr_evenShift_mem` (`FamilyW.lean`)
     include `0` in the cross-correlation target set.

4. **Theorem 4 `(3)` and `(4)`: Half-Integer Exponent `(n + e)/2 + 1` When `e` Is Odd**
   (`main.tex:524–541`, `arXiv:1101.3398v1`):
   - Items `(3)(a)–(c)` and `(4)(a)–(c)` of Theorem 4 write $2^{(n+e)/2 + 1}$ without assuming
     $e$ is even. When $e \ge 3$ is odd, $n + e = 2k + 1$ with $k = \lfloor (n+e)/2 \rfloor$, and
     every nonzero Case `(2)` value $w = \varsigma(\eta_1, \gamma_2, \delta)$ satisfies
     $w + w^* = \pm 2^{k+1}$ (`varsigma_add_star_case2_odd`), giving values $-2 \pm 2^{k+1}$ and
     $2 \mp 2^{k+1}$ strictly outside the literal sets on the affine trace-hyperplane half-set
     $G = \{x \mid \mathrm{tr}_1^n(x_0 x) = 1\}$
     (`Papers.arxiv_1101_3398.erratum_theorem4_odd_e_half_exponent`, witness at
     `(e, l, n) = (3, 1, 6)` in `Papers.arxiv_1101_3398.erratum_theorem4_odd_e_witness`).
   - *Resolution*: `familyW_corr_oddShift_mem` and `familyW_corr_evenShift_mem` (`FamilyW.lean`)
     use integer division `(e * (2 * l) + e) / 2 + 1` (`= k + 1`), while
     `familyW_corr_oddShift_mem_of_even` and `familyW_corr_evenShift_mem_of_even` specialize the
     exact real-exponent threshold under `Even e`.

- **Notational and display notes**:
  - `main.tex:207` (Definition 1): writes an enumeration of $G_C \times \dots \times G_C$ for the
    $2^{\rho n}$ parameter tuples of $\mathcal{L}$, whereas $|G_C| = 2^n - 1$ and the index space
    of cardinality $2^{\rho n}$ is $T^\rho$ where $T = G_C \cup \{0\}$ (matching `main.tex:313` and
    Theorem 2 `(1)`). `LParams e m ρ` uses the exact $2^{\rho n}$-element space $T^\rho$.
  - `main.tex:331` (Theorem 1): states "smaller than $1 + 2^{(n + 2(\rho - 1) + 2e)/2}$", matching
    Eq. `(6)` (`|R + 1| ≤ 2^{(n+2(\rho-1)+2e)/2}`, `main.tex:297`) and the signal-set specification
    `(2^n - 1, 2^{n\rho} + 1, 1 + 2^{(n + 2(\rho - 1) + 2e)/2})` (`main.tex:333`) with `≤`.
  - `main.tex:565–567` (Theorem 4 proof, even shift): the display equations write
    $\varsigma(\eta_i, \eta_j + 1, \delta)$ in place of $\varsigma(\eta_i, \eta_j, \delta)$; the
    half-period reduction uses $\varsigma(\eta_i, \eta_j, \delta)$ (`corr_familyW_even_formulas`).
  - `main.tex:581` (Theorem 5 `(2)`): the display equation prints $LS(u_i) = \frac{n(n+e)}{2e} + 2$
    for $LS(v_i) = \frac{n(n+e)}{2e} + 2$ (`familyWVSeq_linearSpan`).

## Module Map

| Module | Source correspondence (`main.tex`) | Key declarations (`Papers.arxiv_1101_3398.*`) |
| :--- | :--- | :--- |
| `Papers/arxiv_1101_3398.lean` | Root umbrella | Re-exports all 16 submodules |
| `GaloisRingBase.lean` | §2.2 Eq. `(1)`, `G_A × G_C`, `β` | `GF2`, `GR4`, `existsUnique_twoAdic_teichmullerTwo`, `modTwo`, `principalUnitsGR4`, `gr4UnitsMulEquiv`, `teichmullerGen` |
| `GaloisRing.lean` | §2.2 `σ`, `Tr`, `tr`; §3 `P(x)` & Eq. `(2)` | `frobeniusEnd`, `grTrace`, `frobeniusEnd_grTrace`, `grAbsTrace`, `gfTrace`, `gfPartialTrace`, `quadFormP`, `two_mul_quadFormP_add` |
| `GaloisRingQuotient.lean` | §2.2 quotient `Z_4[x]/(f)`; §2.3 LFSR | `IsPrimitivePolyGF2`, `IsBasicPrimitiveZ4`, `exists_isBasicPrimitive_quotientEquiv_GR4`, `IsPeriodicLFSRRecurrence`, `linearSpan_eq_sInf_lfsr` |
| `Correlation.lean` | §2.1, §3.1 squaring & root bound | `QuadriphaseSeq`, `omega`, `omegaPow`, `quadriphaseCorr`, `maxCorrMagnitude`, `sum_omegaPow_twoMulOfGF2_gfAbsTrace`, `normSq_teichmullerSum_eq`, `gaussianInt_mem_of_normSq_eq_four_pow`, `gaussianInt_mem_of_normSq_eq_two_pow_odd`, `card_roots_linFrob` |
| `Varsigma.lean` | §3.3 Eqs. `(9)`–`(10)`, §4 Eq. `(11)` | `varsigma`, `varsigma_case2_normSq`, `varsigma_mem_spectrum`, `varsigma_mem_spectrum_of_even` |
| `FamilyL.lean` | §3 Def. 1, Lemma 1, Eqs. `(6)`–`(8)`, Thm. 1 | `LParams`, `familyLSeq`, `familyLTopSeq`, `familyL`, `card_familyL_index`, `familyL_cyclically_distinct`, `familyL_injective`, `card_range_familyL`, `familyL_corr_eq6`, `familyL_corr_eq7`, `familyL_corr_eq8`, `familyL_corr_bound`, `familyL_maxCorrMagnitude_le` |
| `FamilyV.lean` | §3.3 Family `𝒱`, Thm. 3 | `familyVSeq`, `familyV`, `familyVSeq_eq_familyLSeq`, `card_familyV_index`, `familyV_cyclically_distinct`, `familyV_injective`, `card_range_familyV`, `familyV_nontrivial_corr_mem`, `familyV_nontrivial_corr_mem_of_even` |
| `FamilyW.lean` | §4 Def. 2, `main.tex:552–569`, Thm. 4 `(1)`–`(4)` | `IsValidHalfSet`, `isValidHalfSet_iff_gr4`, `exists_validHalfSet`, `familyWUSeq`, `familyWVSeq`, `familyW`, `card_familyW_index`, `familyW_cyclically_distinct`, `familyW_injective`, `card_range_familyW`, `varsigma_add_one_left`, `corr_familyW_even_formulas`, `corr_familyW_odd_formulas`, `familyW_corr_halfPeriod`, `familyW_corr_zero`, `familyW_corr_oddShift_mem`, `familyW_corr_evenShift_mem`, `familyW_corr_oddShift_mem_of_even`, `familyW_corr_evenShift_mem_of_even` |
| `LinearSpan.lean` | §2.3, §3.2 Thm. 2 `(2)` | `IsCharacteristicPoly`, `linearSpan`, `IsCharacteristicPolyGF2`, `isCharacteristicPoly_grAbsTrace_hensel`, `familyLTopSeq_linearSpan` |
| `CyclotomicDegrees.lean` | §3.2 cyclotomic coset degrees | `natDegree_minpoly_pow_one_add_two_pow_lt_half`, `natDegree_minpoly_pow_one_add_two_pow_half`, `minpoly_pow_one_add_two_pow_ne`, `exists_monic_quot_isCharacteristicPolyGF2` |
| `Theorem2LinearSpan.lean` | §2.3, §3.2 sets `A`, `B` & count | `indexSetA`, `indexSetB`, `card_indexSetA`, `card_indexSetB`, `linearSpan_grAbsTrace_add_twoMulOfZ2`, `linearSpan_grAbsTrace_add_sum_partialTrace`, `familyL_linearSpan_count` |
| `Theorem2OddEven.lean` | §3.2 Thm. 2 `(1)` (all `m ≥ 2`) | `familyL_linearSpan_of_odd`, `familyL_linearSpan_of_even`, `familyL_linearSpan`, `card_familyL_seq_with_linearSpan_pattern` |
| `Theorem5Setup.lean` | §4 Thm. 5 setup & lift | `exists_lift_neg_teichmullerHalf`, `familyWUSeq_eq_grAbsTrace_zeta`, `exists_quot_charPolyGF2_halfGen`, `isCharacteristicPolyGF2_even_indices` |
| `Theorem5LinearSpan.lean` | §4 Thm. 5 `(1)` & `(2)` | `familyWUSeq_linearSpan`, `familyWVSeq_linearSpan` |
| `ErrataAnalysis.lean` | Parseval & trace analysis for Thms. 2–4 | `exists_case2_delta`, `exists_modTwo_teichmullerGen_pow_even_odd`, `varsigma_normSq_sum_eq`, `exists_varsigma_eq_zero_in_halfSet`, `exists_halfSet_varsigma_ne_zero`, `varsigma_add_star_case2_odd`, `two_pow_k_add_one_ne_diffSet` |
| `Errata.lean` | Non-vacuity & formalized counterexamples | `exists_validHalfSet_nonzero`, `intendedDomain_nonvacuous_witness`, `erratum_theorem2_literal_A_empty`, `erratum_theorem2_literal_B_condition`, `erratum_theorem3_odd_e_half_exponent`, `erratum_theorem3_odd_e_witness`, `erratum_theorem4_cross_corr_zero_occurs`, `erratum_theorem4_cross_corr_zero_witness`, `erratum_theorem4_odd_e_half_exponent`, `erratum_theorem4_odd_e_witness` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_1101_3398'
```
