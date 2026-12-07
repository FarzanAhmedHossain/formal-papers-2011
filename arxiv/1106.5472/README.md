# Quartet Fixed Point Theorems for Nonlinear Contractions in Partially Ordered Metric Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Erdal Karapinar, *Quartet fixed point theorems for nonlinear contractions in partially ordered metric spaces* (`arXiv:1106.5472v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies between the literal statements and proof steps in Erdal Karapinar, *Quartet fixed point theorems for nonlinear contractions in partially ordered metric spaces* (`arXiv:1106.5472v1`, `main.tex`), together with the repaired Lean 4 statements and compiling counterexamples formalized in `namespace Papers.arxiv_1106_5472` under standard Lean axioms.

### 1. 2-by-2 Swap Equations vs. Cyclic Shift Equations in Theorem 16

- **Source location**: `main.tex` (`arXiv:1106.5472v1`), Definitions 12 (lines 288–298) and 14 (lines 317–328), lines 330–332, Theorem 16 (Eq. (2.7), lines 371–395), and proof Eqs. (2.8)–(2.10) (lines 404–411, 415–421, 439–441) and lines 480–499, 640–666, 780–781, and 807.
- **Note**:
  1. Definition 14 defines a quartet coincidence point of `F` and `g` via cyclic shifts:
     `F(x, y, z, w) = g(x)`, `F(y, z, w, x) = g(y)`, `F(z, w, x, y) = g(z)`, `F(w, x, y, z) = g(w)`,
     whereas Definition 12 and the statement of Theorem 16 use 2-by-2 swaps:
     `F(x, y, z, w) = g(x)`, `F(x, w, z, y) = g(y)`, `F(z, y, x, w) = g(z)`, `F(z, w, x, y) = g(w)`.
     Contrary to lines 330–332, even when `g = id` on `ℝ`, these two conditions define distinct subsets of `ℝ^4`.
  2. In the proof of Theorem 16, Eq. (2.8) constructs the iterative sequence using the 2-by-2 swap formulas and Eqs. (2.9) and (2.10) assert that `{g(y_n)}` and `{g(w_n)}` are non-increasing. Because `F(x, y, z, w)` is `g`-nondecreasing in `x, z` and `g`-nonincreasing in `y, w`, when `g(x_0) ≤ g(x_1)`, `g(y_1) ≤ g(y_0)`, `g(z_0) ≤ g(z_1)`, and `g(w_1) ≤ g(w_0)`, the swap term `F(x_1, w_1, z_1, y_1)` increases rather than decreases (`F(x_0, w_0, z_0, y_0) ≤ F(x_1, w_1, z_1, y_1)`). Moreover, in branch `(b)` (order-regular `X`), Theorem 16 with the 2-by-2 swap seeding Eq. (2.7) fails to admit either a 2-by-2 swap or a cyclic quartet fixed point even when `g = id`. Beginning at lines 480, 489, and 499 (and continuing through lines 640, 652, 666, 780–781, and 807), the proof switches to the cyclic shifts `F(y_n, z_n, w_n, x_n)`, `F(z_n, w_n, x_n, y_n)`, and `F(w_n, x_n, y_n, z_n)`.
- **Formalization & Counterexamples**:
  - Both predicates are formalized in `Papers/arxiv-1106.5472/QuartetDefs.lean` (`IsQuartetCoincidencePoint` and `IsCyclicQuartetCoincidencePoint`), and `exists_isQuartetCoincidencePoint_ne_isCyclicQuartetCoincidencePoint` constructs an explicit map `F : ℝ^4 → ℝ` and point `(0, 2, 1, 3)` satisfying the 2-by-2 swap equations for `g = id` while failing the cyclic equations.
  - In `Papers/arxiv-1106.5472/QuartetMain.lean`, `swap_iteration_not_antitone_on_Icc` exhibits a continuous mixed `g`-monotone contraction on `Set.Icc (0 : ℝ) 1` (with continuous monotone `g`, `range F ⊆ range g`, `QuartetCommutes g F`, and `φ(t) = t / (t + 1)`) for which every 2-by-2 swap lift starting at `(0, 1, 0, 1)` satisfies `g(y_1) < g(y_2)` and `g(w_1) < g(w_2)`.
  - In `Papers/arxiv-1106.5472/ContractionSwapCounterexamples.lean`, `counterexample_main_orderRegular_swap_seed_with_id` constructs a compact complete metric poset `ZigZagSpace` satisfying `IsCoupledOrderRegular ZigZagSpace` and a quartet mixed monotone contraction `zigZagF4` (`φ(t) = t / 2`, `g = id`) satisfying the 2-by-2 swap seeding Eq. (2.7) with neither a 2-by-2 swap nor a cyclic quartet fixed point.
  - Replacing the 2-by-2 swap seeding, iteration, and conclusion with the cyclic shifts yields the valid theorems `quartet_coincidence_exists_of_continuous`, `quartet_coincidence_exists_of_orderRegular`, `quartet_coincidence_exists`, and `quartet_fixedPoint_exists`.

### 2. Omitted `g` on the Right-Hand Side of Contraction Eq. (2.6)

- **Source location**: `main.tex` (`arXiv:1106.5472v1`), Theorem 16, Eq. (2.6) vs. proof lines 472, 481, 490, 500, 631–632, 643–644, 655–656, 669–670, and 798–799.
- **Note**: Eq. (2.6) states
  `d(F(x, y, z, w), F(u, v, r, t)) ≤ φ((d(x, u) + d(y, v) + d(z, r) + d(w, t)) / 4)`,
  whereas every application in the proof bounds `d(F(x, y, z, w), F(u, v, r, t))` by
  `φ((d(g(x), g(u)) + d(g(y), g(v)) + d(g(z), g(r)) + d(g(w), g(t))) / 4)`.
  For a continuous monotone `g` that compresses distances faster than `F`, the literal inequality in `X` does not force coincidence points.
- **Formalization & Counterexample**:
  - `quartet_coincidence_exists` in `Papers/arxiv-1106.5472/QuartetMain.lean` uses the `g`-right-hand-side contraction inequality applied throughout the proof.
  - In `Papers/arxiv-1106.5472/ContractionSwapCounterexamples.lean`, `counterexample_main_literal_contraction_without_g_rhs` constructs a closed metric poset `LitContrSpace ⊂ ℝ^4` on which `Continuous litF4`, `Continuous litG`, `Monotone litG`, `IsCoupledOrderRegular LitContrSpace`, `IsQuartetMixedGMonotone litG litF4`, `range litF4 ⊆ range litG`, `QuartetCommutes litG litF4`, both cyclic and 2-by-2 swap seedings, and the literal contraction Eq. (2.6) for `φ(t) = t / 2` all hold simultaneously, yet neither a 2-by-2 swap nor a cyclic quartet coincidence point exists.

### 3. Omitted Continuity of `g` in Theorem 16

- **Source location**: `main.tex` (`arXiv:1106.5472v1`), Theorem 16 (lines 359–398) and proof line 696.
- **Note**: Line 696 deduces `lim_{n → ∞} g(g(x_n)) = g(x)` (and similarly for `y_n, z_n, w_n`) from `lim_{n → ∞} g(x_n) = x` by invoking continuity of `g`, which is omitted from the hypotheses of Theorem 16 (in contrast to Theorem 8, line 197, which assumes `g` is sequentially continuous).
- **Formalization & Counterexamples**:
  - `quartet_coincidence_exists` includes `Continuous g`.
  - In `Papers/arxiv-1106.5472/ContinuityCounterexample.lean`, `counterexample_main_without_continuous_g` constructs a closed metric poset `DiscontCounterSpace ⊂ ℝ` with `Continuous discontF4` (branch `(a)`), `Monotone discontG`, `¬ Continuous discontG`, `¬ SeqContinuous discontG`, both the literal and `g`-right-hand-side contractions for `φ(t) = t / 2`, and both cyclic and 2-by-2 swap seedings, yet no 2-by-2 swap or cyclic quartet coincidence point exists.
  - In `Papers/arxiv-1106.5472/OrderContinuityCounterexample.lean`, `counterexample_main_orderRegular_without_continuous_g` constructs a complete metric poset `OrderRegDiscontSpace` satisfying `CoupledMixedMonotone.IsCoupledOrderRegular OrderRegDiscontSpace` (branch `(b)`), `Monotone ordRegG`, `¬ Continuous ordRegG`, `¬ SeqContinuous ordRegG`, the `g`-right-hand-side contraction for `φ(t) = t / 2`, and both cyclic and 2-by-2 swap seedings, yet no 2-by-2 swap or cyclic quartet coincidence point exists.

### 4. Omitted Monotonicity of `g` and Coupled Seeding Direction in Branch `(b)`

- **Source location**: `main.tex` (`arXiv:1106.5472v1`), Theorem 8 (lines 188–210) and Theorem 16 branch `(b)` (lines 383–388 and 784–802).
- **Note**:
  1. In branch `(b)` of Theorem 16, lines 798–799 apply the contraction inequality Eq. (2.6) to `(g(x_n), g(y_n), g(z_n), g(w_n))` and `(x, y, z, w)`, which requires `g(g(x_n)) ≤ g(x)`, `g(y) ≤ g(g(y_n))`, `g(g(z_n)) ≤ g(z)`, and `g(w) ≤ g(g(w_n))`. Order-regularity yields `g(x_n) ≤ x`, `y ≤ g(y_n)`, `g(z_n) ≤ z`, and `w ≤ g(w_n)` (note that line 789 prints these four inequalities with reversed directions), and passing to `g` requires `Monotone g`, which is omitted from the statement of Theorem 16.
  2. Likewise, in Theorem 8 (quoting Lakshmikantham and Ćirić 2009), branch `(b)` omits `Monotone g` and prints `g(y_0) ≤ F(y_0, x_0)` in line 207 instead of `F(y_0, x_0) ≤ g(y_0)` (whereas branch `(a)` with `Continuous F` remains valid with the printed `g(y_0) ≤ F(y_0, x_0)`, proved as stated in `lakshmikanthamCiric_thm3_continuous`).
- **Formalization & Counterexamples**:
  - `lakshmikanthamCiric_thm3_orderRegular` (`Papers/arxiv-1106.5472/Preliminaries.lean`) includes `Monotone g` and `F (y₀, x₀) ≤ g y₀`, and `quartet_coincidence_exists_of_orderRegular` (`Papers/arxiv-1106.5472/QuartetMain.lean`) includes `Monotone g`.
  - In `Papers/arxiv-1106.5472/Counterexamples.lean`, `counterexample_thm_cor_LC21_without_monotone_g`, `counterexample_lakshmikanthamCiric_without_monotone_g`, `counterexample_main_without_monotone_g`, and `counterexample_cyclic_main_without_monotone_g` construct closed metric posets `CounterSpace, SymCounterSpace ⊂ ℝ × ℝ` satisfying all stated hypotheses of branch `(b)` (including `Continuous g`, `IsCoupledOrderRegular`, and both the literal and `g`-right-hand-side contractions) except `Monotone g`, with no coupled or quartet coincidence points.
  - In `Papers/arxiv-1106.5472/ContractionSwapCounterexamples.lean`, `counterexample_thm_cor_LC21_with_monotone_g_same_dir_seed` shows on `ZigZagSpace` that even when `g = id` (`Monotone id`, `SeqContinuous id`), branch `(b)` of Theorem 8 fails under the printed same-direction seeding `g(x_0) ≤ F(x_0, y_0)` and `g(y_0) ≤ F(y_0, x_0)`.

### 5. Control-Function Class `\Phi` at `t = 0`

- **Source location**: `main.tex` (`arXiv:1106.5472v1`), lines 348–353.
- **Note**: Lines 348–353 define `\Phi` as continuous functions `φ : [0, ∞) → [0, ∞)` satisfying `(i) φ(t) < t` without restricting to `t > 0`, and repeat the label `(i)` for `lim_{r → t+} φ(r) < t for each r > 0`. At `t = 0`, `0 ≤ φ(0) < 0` is contradictory.
- **Formalization & Counterexample**:
  - `not_exists_literal_phi_of_nonneg` in `Papers/arxiv-1106.5472/Counterexamples.lean` proves that no function `φ : ℝ → ℝ` satisfies `(∀ t ≥ 0, 0 ≤ φ t) ∧ (∀ t ≥ 0, φ t < t)`.
  - `IsQuartetPhi` in `Papers/arxiv-1106.5472/QuartetDefs.lean` formalizes `∀ t > 0, φ t < t` on `[0, ∞)` and deduces both `φ 0 = 0` (`IsQuartetPhi.map_zero`) and `lim_{r → t+} φ(r) = φ(t) < t` (`IsQuartetPhi.tendsto_nhdsWithin_Ioi`).

## Source & Attribution

- **Title**: *Quartet fixed point theorems for nonlinear contractions in partially ordered metric spaces* (listed on arXiv metadata as *Quartet fixed point for nonlinear contraction*)
- **Author(s)**: Erdal Karapinar
- **Copyright**: Copyright © 2011 Erdal Karapinar (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1106.5472 (`arXiv:1106.5472v1`); arXiv math.GN (2011)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

Every compiled definition, preliminary theorem, and main quartet coincidence and fixed point theorem in Sections 1–2 of `main.tex` (`arXiv:1106.5472v1`) is formalized inside `namespace Papers.arxiv_1106_5472` under standard Lean axioms (note that although the abstract and introduction mention uniqueness and supporting examples, the compiled manuscript ends after the existence proof of Theorem 16 without stating a uniqueness theorem or worked example):

- **Section 1 Preliminaries** (`Papers/arxiv-1106.5472/Preliminaries.lean`): formalizes the sum product metric `coupledSumDist` and its metric laws, the Bhaskar–Lakshmikantham coupled fixed point theorems (`bhaskarLakshmikantham_thm1`, `bhaskarLakshmikantham_thm2`), the Lakshmikantham–Ćirić coupled coincidence definitions, `g = id` reductions, and theorems (`IsCoupledMixedGMonotone`, `IsCoupledCoincidencePoint`, `CoupledCommutes`, `lakshmikanthamCiric_thm3_continuous`, `lakshmikanthamCiric_thm3_orderRegular`), and the Berinde–Borcut tripled product order, tripled mixed monotone property, and tripled fixed point theorem (`IsTripledLe`, `IsTripledMixedMonotone`, `berindeBorcut_thm4`).
- **Section 2 Definitions** (`Papers/arxiv-1106.5472/QuartetDefs.lean`): formalizes quartet mixed monotonicity (`IsQuartetMixedMonotone`), 2-by-2 swap quartet fixed and coincidence points (`IsQuartetFixedPoint`, `IsQuartetCoincidencePoint`), cyclic quartet coincidence points (`IsCyclicQuartetCoincidencePoint`), quartet mixed `g`-monotonicity (`IsQuartetMixedGMonotone`), commutativity (`QuartetCommutes`), the quartet sum metric (`quartetSumDist`), and the control-function class `Φ` (`IsQuartetPhi`).
- **Repaired Main Theorem** (`Papers/arxiv-1106.5472/QuartetMain.lean`): proves the repaired cyclic quartet coincidence theorem (`quartet_coincidence_exists_of_continuous`, `quartet_coincidence_exists_of_orderRegular`, `quartet_coincidence_exists`) and its `g = id` quartet fixed point specialization (`quartet_fixedPoint_exists`), together with a non-degenerate joint-satisfiability witness on `Set.Icc (0 : ℝ) 1` (`exists_nontrivial_quartet_coincidence_witness`).
- **Statement Discrepancies & Counterexamples** (`Papers/arxiv-1106.5472/Counterexamples.lean`, `ContinuityCounterexample.lean`, `OrderContinuityCounterexample.lean`, `ContractionSwapCounterexamples.lean`): provides explicit compiling counterexamples in Lean demonstrating why each amended hypothesis (`g` inside the contraction right-hand side, cyclic shifts instead of 2-by-2 swaps, `Continuous g` in both branches, `Monotone g` and opposite-direction coupled seeding `F (y₀, x₀) ≤ g y₀` in the order-regular branch, and `t > 0` in `φ(t) < t`) is necessary; see `## Formalization Notes`.

## Module Map

| File | Key Declarations |
|:--- |:--- |
| [`Papers/arxiv-1106.5472.lean`](Papers/arxiv_1106_5472/) | Top-level module re-exporting all seven submodules |
| [`Papers/arxiv-1106.5472/Preliminaries.lean`](Papers/arxiv_1106_5472/Preliminaries.lean) | `coupledSumDist`, `bhaskarLakshmikantham_thm1`, `bhaskarLakshmikantham_thm2`, `IsCoupledMixedGMonotone`, `IsCoupledCoincidencePoint`, `CoupledCommutes`, `lakshmikanthamCiric_thm3_continuous`, `lakshmikanthamCiric_thm3_orderRegular`, `IsTripledLe`, `IsTripledMixedMonotone`, `berindeBorcut_thm4` |
| [`Papers/arxiv-1106.5472/QuartetDefs.lean`](Papers/arxiv_1106_5472/QuartetDefs.lean) | `IsQuartetMixedMonotone`, `IsQuartetFixedPoint`, `IsQuartetMixedGMonotone`, `IsQuartetCoincidencePoint`, `IsCyclicQuartetCoincidencePoint`, `exists_isQuartetCoincidencePoint_ne_isCyclicQuartetCoincidencePoint`, `QuartetCommutes`, `quartetSumDist`, `IsQuartetPhi` |
| [`Papers/arxiv-1106.5472/QuartetMain.lean`](Papers/arxiv_1106_5472/QuartetMain.lean) | `qLiftStep`, `quartet_coincidence_exists_of_continuous`, `quartet_coincidence_exists_of_orderRegular`, `quartet_coincidence_exists`, `quartet_fixedPoint_exists`, `exists_nontrivial_quartet_coincidence_witness`, `swap_iteration_not_antitone_on_Icc` |
| [`Papers/arxiv-1106.5472/Counterexamples.lean`](Papers/arxiv_1106_5472/Counterexamples.lean) | `CounterSpace`, `SymCounterSpace`, `counterexample_thm_cor_LC21_without_monotone_g`, `counterexample_main_without_monotone_g`, `counterexample_lakshmikanthamCiric_without_monotone_g`, `counterexample_cyclic_main_without_monotone_g`, `not_exists_literal_phi_of_nonneg` |
| [`Papers/arxiv-1106.5472/ContinuityCounterexample.lean`](Papers/arxiv_1106_5472/ContinuityCounterexample.lean) | `DiscontCounterSpace`, `discontG`, `discontF4`, `counterexample_main_without_continuous_g` |
| [`Papers/arxiv-1106.5472/OrderContinuityCounterexample.lean`](Papers/arxiv_1106_5472/OrderContinuityCounterexample.lean) | `OrderRegHalf`, `OrderRegDiscontSpace`, `ordRegG`, `ordRegF4`, `counterexample_main_orderRegular_without_continuous_g` |
| [`Papers/arxiv-1106.5472/ContractionSwapCounterexamples.lean`](Papers/arxiv_1106_5472/ContractionSwapCounterexamples.lean) | `LitContrSpace`, `counterexample_main_literal_contraction_without_g_rhs`, `ZigZagSpace`, `counterexample_thm_cor_LC21_with_monotone_g_same_dir_seed`, `counterexample_main_orderRegular_swap_seed_with_id` |
