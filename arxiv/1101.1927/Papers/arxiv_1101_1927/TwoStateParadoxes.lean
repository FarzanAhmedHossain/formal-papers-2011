module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hwee Kuan Lee, "A Finite State Model for
   Time Travel", arXiv:1101.1927 (v1), https://arxiv.org/abs/1101.1927. Original paper copyright
   (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_1101_1927.Defs
public import Papers.arxiv_1101_1927.ModelNormalization

/-!
# Two-State Time Travel Paradoxes and Resolutions

Formalizes the two-state backward-influence dichotomy, the two-state grandfather paradox and its
two resolutions (allowing resurrection or imperfect killing), and Deutsch's unproven theorem
paradox and its resolution from Hwee Kuan Lee, *A Finite State Model for Time Travel*
(`arXiv:1101.1927v1`, Sections II.A–II.C), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1101_1927.twoStateKillMatrix`,
  `Papers.arxiv_1101_1927.twoStateNoResurrectMatrix`,
  `Papers.arxiv_1101_1927.twoStateGeneralMatrix`: canonical two-state transition matrices and
  column-stochasticity characterizations.
- `Papers.arxiv_1101_1927.twoState_backward_influence_dichotomy`,
  `Papers.arxiv_1101_1927.twoState_loopPathProb_eq_mcPathProb_of_v_ne`,
  `Papers.arxiv_1101_1927.twoState_backward_influence_witness`: Section II.A (Eq. (10)) dichotomy
  and non-degenerate witness of backward influence when `V 1 0 = V 1 1`.
- `Papers.arxiv_1101_1927.twoState_grandfather_tv_iff`,
  `Papers.arxiv_1101_1927.twoState_grandfather_dichotomy`,
  `Papers.arxiv_1101_1927.twoState_grandfather_alive_prob_zero`,
  `Papers.arxiv_1101_1927.twoState_grandfather_dead_at_loop_of_b_eq_zero`,
  `Papers.arxiv_1101_1927.twoState_grandfather_resurrection_tv_iff`,
  `Papers.arxiv_1101_1927.twoState_grandfather_resurrection_witness`,
  `Papers.arxiv_1101_1927.twoState_grandfather_imperfect_kill_tv_iff`,
  `Papers.arxiv_1101_1927.twoState_grandfather_imperfect_kill_dichotomy`,
  `Papers.arxiv_1101_1927.twoState_grandfather_imperfect_kill_loop_eq_of_beta_ne_zero`,
  `Papers.arxiv_1101_1927.twoState_grandfather_imperfect_kill_dead_of_beta_eq_zero`,
  `Papers.arxiv_1101_1927.twoState_grandfather_imperfect_kill_witness`: Section II.B (Eq. (11))
  grandfather paradox preclusion and resolutions.
- `Papers.arxiv_1101_1927.deutsch_paradox_precluded`,
  `Papers.arxiv_1101_1927.deutsch_resolution_tv_iff`,
  `Papers.arxiv_1101_1927.deutsch_resolution_witness`: Section II.C Deutsch's unproven theorem
  paradox preclusion and resolution.

## Source correspondence

- `9.tex`, Sections II.A–II.C (Eqs. (10)–(11)).
-/

public section

namespace Papers.arxiv_1101_1927

open Matrix ProbabilityTheory

section CanonicalTwoStateMatrices

/-- Two-state killing matrix `S` sending every previous state to state `0` with probability
`1`. -/
def twoStateKillMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun r _ ↦ if r = 0 then 1 else 0)

theorem twoStateKillMatrix_def :
    twoStateKillMatrix = Matrix.of (fun r _ ↦ if r = 0 then 1 else 0) := by rfl

@[simp]
theorem twoStateKillMatrix_apply (r col : Fin 2) :
    twoStateKillMatrix r col = if r = 0 then 1 else 0 := by rfl

theorem sum_col_twoStateKillMatrix (col : Fin 2) :
    ∑ r : Fin 2, twoStateKillMatrix r col = 1 := by
  simp

theorem twoStateKillMatrix_mem_colStochastic :
    twoStateKillMatrix ∈ colStochastic ℝ (Fin 2) := by
  rw [mem_colStochastic_iff_sum]
  refine ⟨fun r col ↦ ?_, sum_col_twoStateKillMatrix⟩
  rw [twoStateKillMatrix_apply]
  split_ifs <;> norm_num

/-- Two-state transition matrix without resurrection from state `0` to state `1`: column `0` is
`(1, 0)ᵀ` and column `1` is `(1 - c, c)ᵀ`. -/
def twoStateNoResurrectMatrix (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun r col ↦
    if col = 0 then (if r = 0 then 1 else 0) else (if r = 0 then 1 - c else c))

theorem twoStateNoResurrectMatrix_def (c : ℝ) :
    twoStateNoResurrectMatrix c =
      Matrix.of (fun r col ↦
        if col = 0 then (if r = 0 then 1 else 0) else (if r = 0 then 1 - c else c)) := by
  rfl

@[simp]
theorem twoStateNoResurrectMatrix_apply (c : ℝ) (r col : Fin 2) :
    twoStateNoResurrectMatrix c r col =
      if col = 0 then (if r = 0 then 1 else 0) else (if r = 0 then 1 - c else c) := by
  rfl

theorem sum_col_twoStateNoResurrectMatrix (c : ℝ) (col : Fin 2) :
    ∑ r : Fin 2, twoStateNoResurrectMatrix c r col = 1 := by
  fin_cases col <;> simp [Fin.sum_univ_two]

theorem twoStateNoResurrectMatrix_mem_colStochastic_iff (c : ℝ) :
    twoStateNoResurrectMatrix c ∈ colStochastic ℝ (Fin 2) ↔ 0 ≤ c ∧ c ≤ 1 := by
  rw [mem_colStochastic_iff_sum]
  constructor
  · rintro ⟨hnonneg, _⟩
    have h11 : 0 ≤ c := by simpa using hnonneg 1 1
    have h01 : 0 ≤ 1 - c := by simpa using hnonneg 0 1
    exact ⟨h11, by linarith⟩
  · rintro ⟨hc0, hc1⟩
    refine ⟨fun r col ↦ ?_, sum_col_twoStateNoResurrectMatrix c⟩
    fin_cases col <;> fin_cases r <;> simp <;> linarith

theorem twoStateNoResurrectMatrix_zero :
    twoStateNoResurrectMatrix 0 = twoStateKillMatrix := by
  ext r col
  fin_cases col <;> fin_cases r <;> simp

theorem twoStateNoResurrectMatrix_eq_kill_iff (c : ℝ) :
    twoStateNoResurrectMatrix c = twoStateKillMatrix ↔ c = 0 := by
  constructor
  · intro h
    simpa using congrFun (congrFun h 1) 1
  · rintro rfl
    exact twoStateNoResurrectMatrix_zero

/-- General normalized two-state matrix with column `0` equal to `(a, 1 - a)ᵀ` and column `1`
equal to `(1 - b, b)ᵀ`. -/
def twoStateGeneralMatrix (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun r col ↦
    if col = 0 then (if r = 0 then a else 1 - a) else (if r = 0 then 1 - b else b))

theorem twoStateGeneralMatrix_def (a b : ℝ) :
    twoStateGeneralMatrix a b =
      Matrix.of (fun r col ↦
        if col = 0 then (if r = 0 then a else 1 - a) else (if r = 0 then 1 - b else b)) := by
  rfl

@[simp]
theorem twoStateGeneralMatrix_apply (a b : ℝ) (r col : Fin 2) :
    twoStateGeneralMatrix a b r col =
      if col = 0 then (if r = 0 then a else 1 - a) else (if r = 0 then 1 - b else b) := by
  rfl

theorem sum_col_twoStateGeneralMatrix (a b : ℝ) (col : Fin 2) :
    ∑ r : Fin 2, twoStateGeneralMatrix a b r col = 1 := by
  fin_cases col <;> simp [Fin.sum_univ_two]

theorem twoStateGeneralMatrix_mem_colStochastic_iff (a b : ℝ) :
    twoStateGeneralMatrix a b ∈ colStochastic ℝ (Fin 2) ↔
      (0 ≤ a ∧ a ≤ 1) ∧ (0 ≤ b ∧ b ≤ 1) := by
  rw [mem_colStochastic_iff_sum]
  constructor
  · rintro ⟨hnonneg, _⟩
    have h00 : 0 ≤ a := by simpa using hnonneg 0 0
    have h10 : 0 ≤ 1 - a := by simpa using hnonneg 1 0
    have h01 : 0 ≤ 1 - b := by simpa using hnonneg 0 1
    have h11 : 0 ≤ b := by simpa using hnonneg 1 1
    exact ⟨⟨h00, by linarith⟩, ⟨h11, by linarith⟩⟩
  · rintro ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩
    refine ⟨fun r col ↦ ?_, sum_col_twoStateGeneralMatrix a b⟩
    fin_cases col <;> fin_cases r <;> simp <;> linarith

theorem twoStateNoResurrectMatrix_eq_general (c : ℝ) :
    twoStateNoResurrectMatrix c = twoStateGeneralMatrix 1 c := by
  ext r col
  fin_cases col <;> fin_cases r <;> simp

private theorem sum_col_slices {T_hat : Fin 2 → Fin 2 → Fin 2 → ℝ}
    {M₀ M₁ : Matrix (Fin 2) (Fin 2) ℝ}
    (h0 : ∀ a c : Fin 2, T_hat a c 0 = M₀ a c) (h1 : ∀ a c : Fin 2, T_hat a c 1 = M₁ a c)
    (hM₀ : ∀ c : Fin 2, ∑ a : Fin 2, M₀ a c = 1)
    (hM₁ : ∀ c : Fin 2, ∑ a : Fin 2, M₁ a c = 1) :
    ∀ c d : Fin 2, ∑ a : Fin 2, T_hat a c d = 1 := fun c ↦
  Fin.forall_fin_two.mpr ⟨by simp_rw [h0]; exact hM₀ c, by simp_rw [h1]; exact hM₁ c⟩

private theorem loopForwardMatrix_zero_two (T : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :
    loopForwardMatrix T 0 2 = T 1 := by
  rw [loopForwardMatrix_def, intervalTransition_def]
  change stepRangeProd T (0 + 1) (2 - (0 + 1)) = T 1
  rw [show (2 - (0 + 1) : ℕ) = 0 + 1 by rfl, stepRangeProd_succ_of_lt T (by decide),
    stepRangeProd_zero, Matrix.mul_one]
  rfl

end CanonicalTwoStateMatrices

section Section2_1_BackwardInfluence

/-- Two-state backward-influence dichotomy (Section II.A, Eq. (10)): under `IsLoopCondProb T_hat`,
`V ∈ colStochastic ℝ (Fin 2)`, and `SatisfiesTV T_hat V`, either `V 1 0 = V 1 1` or `T_hat` is
independent of the future state `sFut`. -/
theorem twoState_backward_influence_dichotomy {T_hat : Fin 2 → Fin 2 → Fin 2 → ℝ}
    {V : Matrix (Fin 2) (Fin 2) ℝ}
    (hT_hat : IsLoopCondProb T_hat) (hV : V ∈ colStochastic ℝ (Fin 2))
    (hTV : SatisfiesTV T_hat V) :
    V 1 0 = V 1 1 ∨
      ∀ sPrev sCurr sFut : Fin 2, T_hat sCurr sPrev sFut = T_hat sCurr sPrev 0 := by
  by_cases hVeq : V 1 0 = V 1 1
  · exact Or.inl hVeq
  · refine Or.inr fun sPrev sCurr sFut ↦ ?_
    have h2 := (twoState_tv_iff_of_colStochastic hT_hat hV).mp hTV sPrev
    have h0 : T_hat 0 sPrev 1 = T_hat 0 sPrev 0 :=
      sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr hVeq))
    have hs0 := hT_hat.sum_eq_one sPrev 0
    have hs1 := hT_hat.sum_eq_one sPrev 1
    rw [Fin.sum_univ_two] at hs0 hs1
    have h1 : T_hat 1 sPrev 1 = T_hat 1 sPrev 0 := by linarith
    fin_cases sCurr <;> fin_cases sFut <;> simp [h0, h1]

/-- When `V 1 0 ≠ V 1 1` for `V = loopForwardMatrix T i₀ k`, the backward loop has no effect on
the path probabilities (Section II.A): `loopPathProb` equals `mcPathProb` with step `i₀` replaced
by `T_hat · · 0`. -/
theorem twoState_loopPathProb_eq_mcPathProb_of_v_ne {m : ℕ} {i₀ : Fin m} {k : Fin (m + 1)}
    (p : Fin 2 → ℝ) {T : Fin m → Matrix (Fin 2) (Fin 2) ℝ}
    (hT : ∀ j : Fin m, T j ∈ colStochastic ℝ (Fin 2))
    {T_hat : Fin 2 → Fin 2 → Fin 2 → ℝ}
    (hT_hat : IsLoopCondProb T_hat)
    (hTV : SatisfiesTV T_hat (loopForwardMatrix T i₀ k))
    (hVne : loopForwardMatrix T i₀ k 1 0 ≠ loopForwardMatrix T i₀ k 1 1) :
    loopPathProb i₀ k p T T_hat =
      mcPathProb p (Function.update T i₀ (Matrix.of fun a b ↦ T_hat a b 0)) := by
  have hVcol := loopForwardMatrix_mem_colStochastic hT i₀ k
  have hIndep := (twoState_backward_influence_dichotomy hT_hat hVcol hTV).resolve_left hVne
  funext π
  simp only [loopPathProb_apply, mcPathProb_apply]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · subst hj
    rw [Function.update_self, Matrix.of_apply]
    exact hIndep (π j.castSucc) (π j.succ) (π k)
  · rw [Function.update_of_ne hj]

/-- Non-degenerate two-state backward-influence witness (`m = 2`, `i₀ = 0`, `k = 2`) where
`V 1 0 = V 1 1` allows `T_hat` to depend nontrivially on the future state `sFut` while keeping
`loopPathProb` a valid probability distribution. -/
theorem twoState_backward_influence_witness :
    ∃ (p : Fin 2 → ℝ) (T : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (T_hat : Fin 2 → Fin 2 → Fin 2 → ℝ),
      IsProbDist p ∧
      (∀ j : Fin 2, T j ∈ colStochastic ℝ (Fin 2)) ∧
      IsLoopCondProb T_hat ∧
      SatisfiesTV T_hat (loopForwardMatrix T 0 2) ∧
      IsProbDist (loopPathProb 0 2 p T T_hat) ∧
      loopForwardMatrix T 0 2 1 0 = loopForwardMatrix T 0 2 1 1 ∧
      T_hat 0 1 1 ≠ T_hat 0 1 0 := by
  let p : Fin 2 → ℝ := binaryPrior (1 / 2)
  let T : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ twoStateGeneralMatrix (2 / 3) (1 / 3)
  let T_hat : Fin 2 → Fin 2 → Fin 2 → ℝ := fun sCurr sPrev sFut ↦
    if sFut = 0 then twoStateGeneralMatrix (1 / 4) (3 / 4) sCurr sPrev
    else twoStateGeneralMatrix (3 / 4) (1 / 4) sCurr sPrev
  have hp : IsProbDist p := isProbDist_binaryPrior (by norm_num) (by norm_num)
  have hT : ∀ j : Fin 2, T j ∈ colStochastic ℝ (Fin 2) := fun _ ↦
    (twoStateGeneralMatrix_mem_colStochastic_iff (2 / 3) (1 / 3)).mpr (by norm_num)
  have hT_hat : IsLoopCondProb T_hat := by
    rw [isLoopCondProb_iff_colStochastic, Fin.forall_fin_two]
    have h0 : Matrix.of (fun a b ↦ T_hat a b 0) = twoStateGeneralMatrix (1 / 4) (3 / 4) := by
      ext a b; simp [T_hat]
    have h1 : Matrix.of (fun a b ↦ T_hat a b 1) = twoStateGeneralMatrix (3 / 4) (1 / 4) := by
      ext a b; simp [T_hat]
    rw [h0, h1]
    exact ⟨(twoStateGeneralMatrix_mem_colStochastic_iff (1 / 4) (3 / 4)).mpr (by norm_num),
      (twoStateGeneralMatrix_mem_colStochastic_iff (3 / 4) (1 / 4)).mpr (by norm_num)⟩
  have hVeq : loopForwardMatrix T 0 2 1 0 = loopForwardMatrix T 0 2 1 1 := by
    rw [loopForwardMatrix_zero_two]; simp [T]; norm_num
  have hTV : SatisfiesTV T_hat (loopForwardMatrix T 0 2) := by
    rw [twoState_tv_iff_of_colStochastic hT_hat (loopForwardMatrix_mem_colStochastic hT 0 2)]
    intro sPrev
    rw [hVeq, sub_self, mul_zero]
  have hProb := isProbDist_loopPathProb (by decide : (0 : Fin 2).succ ≤ 2) hp hT hT_hat hTV
  have hTne : T_hat 0 1 1 ≠ T_hat 0 1 0 := by simp [T_hat]; norm_num
  exact ⟨p, T, T_hat, hp, hT, hT_hat, hTV, hProb, hVeq, hTne⟩

end Section2_1_BackwardInfluence

section Section2_2_GrandfatherParadox

/-- Two-state grandfather consistency equation (Section II.B, Eq. (11)): when `T_hat · · 1` is the
killing matrix, `T_hat · · 0` is `twoStateNoResurrectMatrix b`, and
`V = twoStateNoResurrectMatrix β`, `SatisfiesTV T_hat V` holds iff `b * β = 0`. -/
theorem twoState_grandfather_tv_iff {T_hat : Fin 2 → Fin 2 → Fin 2 → ℝ} {b β : ℝ}
    (hS : ∀ a c : Fin 2, T_hat a c 1 = twoStateKillMatrix a c)
    (hN : ∀ a c : Fin 2, T_hat a c 0 = twoStateNoResurrectMatrix b a c) :
    SatisfiesTV T_hat (twoStateNoResurrectMatrix β) ↔ b * β = 0 := by
  have hT_hat :=
    sum_col_slices hN hS (sum_col_twoStateNoResurrectMatrix b) sum_col_twoStateKillMatrix
  rw [twoState_tv_iff hT_hat (sum_col_twoStateNoResurrectMatrix β)]
  simp only [Fin.forall_fin_two, hS, hN, twoStateKillMatrix_apply,
    twoStateNoResurrectMatrix_apply]
  norm_num

/-- Parameterization of `twoState_grandfather_tv_iff` in terms of `b_star = 1 - b`, yielding the
paper's condition `(1 - b_star) * β = 0`. -/
theorem twoState_grandfather_tv_iff_b_star {T_hat : Fin 2 → Fin 2 → Fin 2 → ℝ} {b_star β : ℝ}
    (hS : ∀ a c : Fin 2, T_hat a c 1 = twoStateKillMatrix a c)
    (hN : ∀ a c : Fin 2, T_hat a c 0 = twoStateNoResurrectMatrix (1 - b_star) a c) :
    SatisfiesTV T_hat (twoStateNoResurrectMatrix β) ↔ (1 - b_star) * β = 0 :=
  twoState_grandfather_tv_iff hS hN

/-- Two-state grandfather dichotomy (Section II.B): under no resurrection and killing-matrix
assumptions, `SatisfiesTV` forces either `twoStateNoResurrectMatrix b = twoStateKillMatrix`
(`b = 0`) or `β = 0`. -/
theorem twoState_grandfather_dichotomy {T_hat : Fin 2 → Fin 2 → Fin 2 → ℝ} {b β : ℝ}
    (hS : ∀ a c : Fin 2, T_hat a c 1 = twoStateKillMatrix a c)
    (hN : ∀ a c : Fin 2, T_hat a c 0 = twoStateNoResurrectMatrix b a c)
    (hTV : SatisfiesTV T_hat (twoStateNoResurrectMatrix β)) :
    (∀ a c : Fin 2, twoStateNoResurrectMatrix b a c = twoStateKillMatrix a c) ∨ β = 0 := by
  rcases mul_eq_zero.mp ((twoState_grandfather_tv_iff hS hN).mp hTV) with hb | hβ
  · refine Or.inl fun a c ↦ ?_
    rw [hb, twoStateNoResurrectMatrix_zero]
  · exact Or.inr hβ

/-- Parameter form of `twoState_grandfather_dichotomy`: `b = 0 ∨ β = 0`. -/
theorem twoState_grandfather_param_dichotomy {T_hat : Fin 2 → Fin 2 → Fin 2 → ℝ} {b β : ℝ}
    (hS : ∀ a c : Fin 2, T_hat a c 1 = twoStateKillMatrix a c)
    (hN : ∀ a c : Fin 2, T_hat a c 0 = twoStateNoResurrectMatrix b a c)
    (hTV : SatisfiesTV T_hat (twoStateNoResurrectMatrix β)) :
    b = 0 ∨ β = 0 :=
  mul_eq_zero.mp ((twoState_grandfather_tv_iff hS hN).mp hTV)

/-- Preclusion of the two-state grandfather paradox (Section II.B): in either branch of the
dichotomy, the event of being alive at future time `k` (`π k = 1`) has probability `0`, and the
dead event (`π k = 0`) has probability `1`. -/
theorem twoState_grandfather_alive_prob_zero {m : ℕ} {i₀ : Fin m} {k : Fin (m + 1)}
    (hik : i₀.succ ≤ k) {p : Fin 2 → ℝ} (hp : IsProbDist p)
    {T : Fin m → Matrix (Fin 2) (Fin 2) ℝ}
    (hT : ∀ j : Fin m, T j ∈ colStochastic ℝ (Fin 2))
    {T_hat : Fin 2 → Fin 2 → Fin 2 → ℝ} {b β : ℝ}
    (hV : loopForwardMatrix T i₀ k = twoStateNoResurrectMatrix β)
    (hS : ∀ a c : Fin 2, T_hat a c 1 = twoStateKillMatrix a c)
    (hN : ∀ a c : Fin 2, T_hat a c 0 = twoStateNoResurrectMatrix b a c)
    (hTV : SatisfiesTV T_hat (loopForwardMatrix T i₀ k)) :
    (∑ π : Fin (m + 1) → Fin 2 with π k = 1, loopPathProb i₀ k p T T_hat π = 0) ∧
      (∑ π : Fin (m + 1) → Fin 2 with π k = 0, loopPathProb i₀ k p T T_hat π = 1) := by
  have halive :
      ∑ π : Fin (m + 1) → Fin 2 with π k = 1, loopPathProb i₀ k p T T_hat π = 0 := by
    rw [loopPathProb_marginal_k hik p hT T_hat 1, hV]
    simp [Fin.sum_univ_two, hS]
  have hTV' : SatisfiesTV T_hat (twoStateNoResurrectMatrix β) := by rwa [← hV]
  have hbbeta : b * β = 0 := (twoState_grandfather_tv_iff hS hN).mp hTV'
  have hdead :
      ∑ π : Fin (m + 1) → Fin 2 with π k = 0, loopPathProb i₀ k p T T_hat π = 1 := by
    rw [loopPathProb_marginal_k hik p hT T_hat 0, hV]
    have hinner : ∀ sPrev : Fin 2,
        ∑ sCurr : Fin 2, T_hat sCurr sPrev 0 * twoStateNoResurrectMatrix β 0 sCurr = 1 := by
      intro sPrev
      fin_cases sPrev <;> simp only [Fin.sum_univ_two, hN, twoStateNoResurrectMatrix_apply] <;>
        norm_num
      linarith
    simp_rw [hinner, mul_one]
    exact (isProbDist_prefixDist hT hp i₀).sum_eq_one
  exact ⟨halive, hdead⟩

/-- When `b = 0` (`b_star = 1`, `N = S`) in the two-state grandfather paradox, the agent dies at
the loop step `t = i₀.succ` with probability `1` and survives at `t = i₀.succ` with probability
`0` (Section II.B). -/
theorem twoState_grandfather_dead_at_loop_of_b_eq_zero {m : ℕ} {i₀ : Fin m} {k : Fin (m + 1)}
    (p : Fin 2 → ℝ) {T : Fin m → Matrix (Fin 2) (Fin 2) ℝ}
    (hT : ∀ j : Fin m, T j ∈ colStochastic ℝ (Fin 2))
    {T_hat : Fin 2 → Fin 2 → Fin 2 → ℝ} (hp : IsProbDist p)
    (hik : i₀.succ ≤ k)
    (hS : ∀ a c : Fin 2, T_hat a c 1 = twoStateKillMatrix a c)
    (hN : ∀ a c : Fin 2, T_hat a c 0 = twoStateNoResurrectMatrix 0 a c)
    (hTV : SatisfiesTV T_hat (loopForwardMatrix T i₀ k)) :
    (∑ π : Fin (m + 1) → Fin 2 with π i₀.succ = 0, loopPathProb i₀ k p T T_hat π = 1) ∧
      (∑ π : Fin (m + 1) → Fin 2 with π i₀.succ = 1, loopPathProb i₀ k p T T_hat π = 0) := by
  have halive :
      ∑ π : Fin (m + 1) → Fin 2 with π i₀.succ = 1, loopPathProb i₀ k p T T_hat π = 0 := by
    refine Finset.sum_eq_zero fun π hπ ↦ ?_
    rw [Finset.mem_filter] at hπ
    rw [loopPathProb_apply]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hπ.2]
    have hpk : π k = 0 ∨ π k = 1 := by omega
    rcases hpk with hk0 | hk1
    · rw [hk0, hN, twoStateNoResurrectMatrix_zero, twoStateKillMatrix_apply]
      simp
    · rw [hk1, hS, twoStateKillMatrix_apply]
      simp
  have htot : ∑ π : Fin (m + 1) → Fin 2, loopPathProb i₀ k p T T_hat π = 1 :=
    sum_loopPathProb_eq_one_of_satisfiesTV hik hp hT hTV
  have hsplit :
      (∑ π : Fin (m + 1) → Fin 2 with π i₀.succ = 0, loopPathProb i₀ k p T T_hat π) +
          (∑ π : Fin (m + 1) → Fin 2 with π i₀.succ = 1, loopPathProb i₀ k p T T_hat π) =
        ∑ π : Fin (m + 1) → Fin 2, loopPathProb i₀ k p T T_hat π := by
    have hne : ∀ π : Fin (m + 1) → Fin 2, π i₀.succ ≠ 0 ↔ π i₀.succ = 1 := by
      intro π; omega
    have hsum := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun π : Fin (m + 1) → Fin 2 ↦ π i₀.succ = 0) (loopPathProb i₀ k p T T_hat)
    simpa only [hne] using hsum
  exact ⟨by linarith, halive⟩

/-- Grandfather paradox resolution by allowing resurrection (Section II.B): when
`V = twoStateGeneralMatrix (1 - α_star) β`, `SatisfiesTV T_hat V` holds iff
`b * (α_star - β) = 0`. -/
theorem twoState_grandfather_resurrection_tv_iff {T_hat : Fin 2 → Fin 2 → Fin 2 → ℝ}
    {b α_star β : ℝ}
    (hS : ∀ a c : Fin 2, T_hat a c 1 = twoStateKillMatrix a c)
    (hN : ∀ a c : Fin 2, T_hat a c 0 = twoStateNoResurrectMatrix b a c) :
    SatisfiesTV T_hat (twoStateGeneralMatrix (1 - α_star) β) ↔ b * (α_star - β) = 0 := by
  have hT_hat :=
    sum_col_slices hN hS (sum_col_twoStateNoResurrectMatrix b) sum_col_twoStateKillMatrix
  rw [twoState_tv_iff hT_hat (sum_col_twoStateGeneralMatrix (1 - α_star) β)]
  simp only [Fin.forall_fin_two, hS, hN, twoStateKillMatrix_apply,
    twoStateNoResurrectMatrix_apply, twoStateGeneralMatrix_apply]
  norm_num

/-- Concrete witness (`m = 2`, `i₀ = 0`, `k = 2`) for the resurrection resolution of the two-state
grandfather paradox with `0 < α_star = β < 1`, `b = 1` (`N ≠ S`), and strictly positive
probability of being alive at time `2`. -/
theorem twoState_grandfather_resurrection_witness :
    ∃ (p : Fin 2 → ℝ) (T : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (T_hat : Fin 2 → Fin 2 → Fin 2 → ℝ) (α_star β : ℝ),
      IsProbDist p ∧
      (∀ j : Fin 2, T j ∈ colStochastic ℝ (Fin 2)) ∧
      IsLoopCondProb T_hat ∧
      0 < α_star ∧ α_star < 1 ∧ α_star = β ∧
      loopForwardMatrix T 0 2 = twoStateGeneralMatrix (1 - α_star) β ∧
      (∀ a c : Fin 2, T_hat a c 1 = twoStateKillMatrix a c) ∧
      (∀ a c : Fin 2, T_hat a c 0 = twoStateNoResurrectMatrix 1 a c) ∧
      twoStateNoResurrectMatrix (1 : ℝ) ≠ twoStateKillMatrix ∧
      SatisfiesTV T_hat (loopForwardMatrix T 0 2) ∧
      IsProbDist (loopPathProb 0 2 p T T_hat) ∧
      0 < ∑ π : Fin 3 → Fin 2 with π 2 = 1, loopPathProb 0 2 p T T_hat π := by
  let p : Fin 2 → ℝ := binaryPrior (1 / 2)
  let T : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ twoStateGeneralMatrix (1 / 2) (1 / 2)
  let T_hat : Fin 2 → Fin 2 → Fin 2 → ℝ := fun sCurr sPrev sFut ↦
    if sFut = 0 then twoStateNoResurrectMatrix 1 sCurr sPrev else twoStateKillMatrix sCurr sPrev
  have hp : IsProbDist p := isProbDist_binaryPrior (by norm_num) (by norm_num)
  have hT : ∀ j : Fin 2, T j ∈ colStochastic ℝ (Fin 2) := fun _ ↦
    (twoStateGeneralMatrix_mem_colStochastic_iff (1 / 2) (1 / 2)).mpr (by norm_num)
  have hS : ∀ a c : Fin 2, T_hat a c 1 = twoStateKillMatrix a c := fun a c ↦ by simp [T_hat]
  have hN : ∀ a c : Fin 2, T_hat a c 0 = twoStateNoResurrectMatrix 1 a c := fun a c ↦ by
    simp [T_hat]
  have hT_hat : IsLoopCondProb T_hat := by
    rw [isLoopCondProb_iff_colStochastic, Fin.forall_fin_two]
    have h0 : Matrix.of (fun a b ↦ T_hat a b 0) = twoStateNoResurrectMatrix 1 := by
      ext a b; exact hN a b
    have h1 : Matrix.of (fun a b ↦ T_hat a b 1) = twoStateKillMatrix := by
      ext a b; exact hS a b
    rw [h0, h1]
    exact ⟨(twoStateNoResurrectMatrix_mem_colStochastic_iff 1).mpr (by norm_num),
      twoStateKillMatrix_mem_colStochastic⟩
  have hV : loopForwardMatrix T 0 2 = twoStateGeneralMatrix (1 - 1 / 2) (1 / 2) := by
    rw [loopForwardMatrix_zero_two]; simp [T]; norm_num
  have hNS : twoStateNoResurrectMatrix (1 : ℝ) ≠ twoStateKillMatrix := by
    rw [ne_eq, twoStateNoResurrectMatrix_eq_kill_iff]; norm_num
  have hTV : SatisfiesTV T_hat (loopForwardMatrix T 0 2) := by
    rw [hV, twoState_grandfather_resurrection_tv_iff hS hN]; norm_num
  have hProb := isProbDist_loopPathProb (by decide : (0 : Fin 2).succ ≤ 2) hp hT hT_hat hTV
  have hPos : 0 < ∑ π : Fin 3 → Fin 2 with π 2 = 1, loopPathProb 0 2 p T T_hat π := by
    rw [loopPathProb_marginal_k (by decide : (0 : Fin 2).succ ≤ 2) p hT T_hat 1, hV]
    simp only [Fin.sum_univ_two, hS, twoStateKillMatrix_apply, twoStateGeneralMatrix_apply,
      prefixDist_zero]
    norm_num [p]
  exact ⟨p, T, T_hat, 1 / 2, 1 / 2, hp, hT, hT_hat, by norm_num, by norm_num, rfl, hV, hS, hN,
    hNS, hTV, hProb, hPos⟩

/-- Grandfather paradox resolution by imperfect killing (Section II.B): when
`T_hat · · 1 = twoStateNoResurrectMatrix lam`, `T_hat · · 0 = twoStateNoResurrectMatrix b`, and
`V = twoStateNoResurrectMatrix β`, `SatisfiesTV T_hat V` holds iff `β * (lam - b) = 0`. -/
theorem twoState_grandfather_imperfect_kill_tv_iff {T_hat : Fin 2 → Fin 2 → Fin 2 → ℝ}
    {lam b β : ℝ}
    (hS : ∀ a c : Fin 2, T_hat a c 1 = twoStateNoResurrectMatrix lam a c)
    (hN : ∀ a c : Fin 2, T_hat a c 0 = twoStateNoResurrectMatrix b a c) :
    SatisfiesTV T_hat (twoStateNoResurrectMatrix β) ↔ β * (lam - b) = 0 := by
  have hT_hat := sum_col_slices hN hS
    (sum_col_twoStateNoResurrectMatrix b) (sum_col_twoStateNoResurrectMatrix lam)
  rw [twoState_tv_iff hT_hat (sum_col_twoStateNoResurrectMatrix β)]
  simp only [Fin.forall_fin_two, hS, hN, twoStateNoResurrectMatrix_apply]
  norm_num
  simp only [sub_eq_zero, or_comm, eq_comm]

/-- Dichotomy for imperfect killing (Section II.B): `SatisfiesTV` forces `β = 0` or `lam = b`
(in which case `S = N` and the backward signal cannot alter the past transition). -/
theorem twoState_grandfather_imperfect_kill_dichotomy {T_hat : Fin 2 → Fin 2 → Fin 2 → ℝ}
    {lam b β : ℝ}
    (hS : ∀ a c : Fin 2, T_hat a c 1 = twoStateNoResurrectMatrix lam a c)
    (hN : ∀ a c : Fin 2, T_hat a c 0 = twoStateNoResurrectMatrix b a c)
    (hTV : SatisfiesTV T_hat (twoStateNoResurrectMatrix β)) :
    β = 0 ∨ lam = b := by
  rcases mul_eq_zero.mp ((twoState_grandfather_imperfect_kill_tv_iff hS hN).mp hTV) with
    hβ | hdiff
  · exact Or.inl hβ
  · exact Or.inr (sub_eq_zero.mp hdiff)

/-- When `β ≠ 0` under imperfect killing, `lam = b` (`S = N`), so the future signal leaves the
transition probabilities at `t = i₀.succ` unchanged and `loopPathProb` equals a standard Markov
chain weight (Section II.B). -/
theorem twoState_grandfather_imperfect_kill_loop_eq_of_beta_ne_zero {m : ℕ} {i₀ : Fin m}
    {k : Fin (m + 1)} (p : Fin 2 → ℝ) (T : Fin m → Matrix (Fin 2) (Fin 2) ℝ)
    {T_hat : Fin 2 → Fin 2 → Fin 2 → ℝ} {lam b β : ℝ}
    (hS : ∀ a c : Fin 2, T_hat a c 1 = twoStateNoResurrectMatrix lam a c)
    (hN : ∀ a c : Fin 2, T_hat a c 0 = twoStateNoResurrectMatrix b a c)
    (hTV : SatisfiesTV T_hat (twoStateNoResurrectMatrix β)) (hβ : β ≠ 0) :
    twoStateNoResurrectMatrix lam = twoStateNoResurrectMatrix b ∧
      loopPathProb i₀ k p T T_hat =
        mcPathProb p (Function.update T i₀ (twoStateNoResurrectMatrix b)) := by
  have hlam : lam = b :=
    (twoState_grandfather_imperfect_kill_dichotomy hS hN hTV).resolve_left hβ
  refine ⟨by rw [hlam], ?_⟩
  funext π
  simp only [loopPathProb_apply, mcPathProb_apply]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · subst hj
    rw [Function.update_self]
    have hpk : π k = 0 ∨ π k = 1 := by omega
    rcases hpk with hk0 | hk1
    · rw [hk0, hN]
    · rw [hk1, hS, hlam]
  · rw [Function.update_of_ne hj]

/-- When `β = 0` under imperfect killing (Section II.B), `V = twoStateNoResurrectMatrix 0` forces
the agent to die between `t = i₀.succ` and `t = k` with probability `1` (`P(σ_k = 1) = 0` and
`P(σ_k = 0) = 1`). -/
theorem twoState_grandfather_imperfect_kill_dead_of_beta_eq_zero {m : ℕ} {i₀ : Fin m}
    {k : Fin (m + 1)} (hik : i₀.succ ≤ k) {p : Fin 2 → ℝ} (hp : IsProbDist p)
    {T : Fin m → Matrix (Fin 2) (Fin 2) ℝ}
    (hT : ∀ j : Fin m, T j ∈ colStochastic ℝ (Fin 2))
    {T_hat : Fin 2 → Fin 2 → Fin 2 → ℝ} (hT_hat : IsLoopCondProb T_hat)
    (hV : loopForwardMatrix T i₀ k = twoStateNoResurrectMatrix 0) :
    (∑ π : Fin (m + 1) → Fin 2 with π k = 1, loopPathProb i₀ k p T T_hat π = 0) ∧
      (∑ π : Fin (m + 1) → Fin 2 with π k = 0, loopPathProb i₀ k p T T_hat π = 1) := by
  have halive :
      ∑ π : Fin (m + 1) → Fin 2 with π k = 1, loopPathProb i₀ k p T T_hat π = 0 := by
    rw [loopPathProb_marginal_k hik p hT T_hat 1, hV]
    simp
  have hdead :
      ∑ π : Fin (m + 1) → Fin 2 with π k = 0, loopPathProb i₀ k p T T_hat π = 1 := by
    rw [loopPathProb_marginal_k hik p hT T_hat 0, hV]
    have hinner : ∀ sPrev : Fin 2,
        ∑ sCurr : Fin 2, T_hat sCurr sPrev 0 * twoStateNoResurrectMatrix 0 0 sCurr = 1 := by
      intro sPrev
      have hs := hT_hat.sum_eq_one sPrev 0
      rw [Fin.sum_univ_two] at hs ⊢
      simpa using hs
    simp_rw [hinner, mul_one]
    exact (isProbDist_prefixDist hT hp i₀).sum_eq_one
  exact ⟨halive, hdead⟩

/-- Concrete witness (`m = 2`, `i₀ = 0`, `k = 2`) for the imperfect-killing resolution of the
two-state grandfather paradox with `0 < lam = b`, `0 < β`, and strictly positive probability of
being alive at time `2`. -/
theorem twoState_grandfather_imperfect_kill_witness :
    ∃ (p : Fin 2 → ℝ) (T : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (T_hat : Fin 2 → Fin 2 → Fin 2 → ℝ) (lam b β : ℝ),
      IsProbDist p ∧
      (∀ j : Fin 2, T j ∈ colStochastic ℝ (Fin 2)) ∧
      IsLoopCondProb T_hat ∧
      0 < lam ∧ lam ≤ 1 ∧ lam = b ∧ 0 < β ∧ β ≤ 1 ∧
      loopForwardMatrix T 0 2 = twoStateNoResurrectMatrix β ∧
      (∀ a c : Fin 2, T_hat a c 1 = twoStateNoResurrectMatrix lam a c) ∧
      (∀ a c : Fin 2, T_hat a c 0 = twoStateNoResurrectMatrix b a c) ∧
      SatisfiesTV T_hat (loopForwardMatrix T 0 2) ∧
      IsProbDist (loopPathProb 0 2 p T T_hat) ∧
      0 < ∑ π : Fin 3 → Fin 2 with π 2 = 1, loopPathProb 0 2 p T T_hat π := by
  let p : Fin 2 → ℝ := binaryPrior (1 / 2)
  let T : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ twoStateNoResurrectMatrix (1 / 2)
  let T_hat : Fin 2 → Fin 2 → Fin 2 → ℝ := fun sCurr sPrev _ ↦
    twoStateNoResurrectMatrix (1 / 2) sCurr sPrev
  have hp : IsProbDist p := isProbDist_binaryPrior (by norm_num) (by norm_num)
  have hT : ∀ j : Fin 2, T j ∈ colStochastic ℝ (Fin 2) := fun _ ↦
    (twoStateNoResurrectMatrix_mem_colStochastic_iff (1 / 2)).mpr (by norm_num)
  have hS : ∀ a c : Fin 2, T_hat a c 1 = twoStateNoResurrectMatrix (1 / 2) a c := fun _ _ ↦ rfl
  have hN : ∀ a c : Fin 2, T_hat a c 0 = twoStateNoResurrectMatrix (1 / 2) a c := fun _ _ ↦ rfl
  have hT_hat : IsLoopCondProb T_hat := by
    rw [isLoopCondProb_iff_colStochastic]
    intro c
    have heq : Matrix.of (fun a b ↦ T_hat a b c) = twoStateNoResurrectMatrix (1 / 2) := rfl
    rw [heq]
    exact (twoStateNoResurrectMatrix_mem_colStochastic_iff (1 / 2)).mpr (by norm_num)
  have hV : loopForwardMatrix T 0 2 = twoStateNoResurrectMatrix (1 / 2) :=
    loopForwardMatrix_zero_two T
  have hTV : SatisfiesTV T_hat (loopForwardMatrix T 0 2) := by
    rw [hV, twoState_grandfather_imperfect_kill_tv_iff hS hN]; norm_num
  have hProb := isProbDist_loopPathProb (by decide : (0 : Fin 2).succ ≤ 2) hp hT hT_hat hTV
  have hPos : 0 < ∑ π : Fin 3 → Fin 2 with π 2 = 1, loopPathProb 0 2 p T T_hat π := by
    rw [loopPathProb_marginal_k (by decide : (0 : Fin 2).succ ≤ 2) p hT T_hat 1, hV]
    simp only [Fin.sum_univ_two, hS, twoStateNoResurrectMatrix_apply, prefixDist_zero]
    norm_num [p]
  exact ⟨p, T, T_hat, 1 / 2, 1 / 2, 1 / 2, hp, hT, hT_hat, by norm_num, by norm_num, rfl,
    by norm_num, by norm_num, hV, hS, hN, hTV, hProb, hPos⟩

end Section2_2_GrandfatherParadox

section Section2_3_DeutschParadox

/-- Preclusion of Deutsch's unproven theorem paradox (Section II.C): under `IsLoopCondProb T_hat`,
`V 0 1 = 0` (`β = 1`), `V 1 0 = 0` (`α = 1`), `T_hat 0 1 1 = 0`, and `T_hat 0 1 0 = 1`, the
`sPrev = 1` sum in `SatisfiesTV` evaluates to `2`, so `SatisfiesTV T_hat V` fails. -/
theorem deutsch_paradox_precluded {T_hat : Fin 2 → Fin 2 → Fin 2 → ℝ} {α β : ℝ}
    (hT_hat : IsLoopCondProb T_hat)
    (hV01 : twoStateGeneralMatrix α β 0 1 = 0)
    (hV10 : twoStateGeneralMatrix α β 1 0 = 0)
    (hT11 : T_hat 0 1 1 = 0) (hT10 : T_hat 0 1 0 = 1) :
    (∑ sCurr : Fin 2, ∑ sFut : Fin 2,
      T_hat sCurr 1 sFut * twoStateGeneralMatrix α β sFut sCurr = 2) ∧
      ¬ SatisfiesTV T_hat (twoStateGeneralMatrix α β) := by
  have hα : α = 1 := by have h : 1 - α = 0 := (by simpa using hV10); linarith
  have hβ : β = 1 := by have h : 1 - β = 0 := (by simpa using hV01); linarith
  have hs0 := hT_hat.sum_eq_one 1 0
  have hs1 := hT_hat.sum_eq_one 1 1
  rw [Fin.sum_univ_two] at hs0 hs1
  have hT110 : T_hat 1 1 0 = 0 := by linarith
  have hT111 : T_hat 1 1 1 = 1 := by linarith
  have hlhs :
      ∑ sCurr : Fin 2, ∑ sFut : Fin 2,
        T_hat sCurr 1 sFut * twoStateGeneralMatrix α β sFut sCurr = 2 := by
    simp only [Fin.sum_univ_two, twoStateGeneralMatrix_apply, hα, hβ, hT10, hT11, hT110, hT111]
    norm_num
  refine ⟨hlhs, fun hTV ↦ ?_⟩
  have h1 := (satisfiesTV_iff.mp hTV) 1
  linarith

/-- Resolution of Deutsch's unproven theorem paradox (Section II.C): relaxing `α = 1` and `β = 1`
while keeping `T_hat 0 1 1 = 0` and `T_hat 0 1 0 = 1`,
`SatisfiesTV T_hat (twoStateGeneralMatrix α β)` holds iff `1 - α = β`. -/
theorem deutsch_resolution_tv_iff {T_hat : Fin 2 → Fin 2 → Fin 2 → ℝ} {α β : ℝ}
    (hT_hat : IsLoopCondProb T_hat)
    (hT11 : T_hat 0 1 1 = 0) (hT10 : T_hat 0 1 0 = 1) :
    SatisfiesTV T_hat (twoStateGeneralMatrix α β) ↔ 1 - α = β := by
  rw [twoState_tv_iff hT_hat.sum_eq_one (sum_col_twoStateGeneralMatrix α β)]
  simp only [Fin.forall_fin_two, hT11, hT10, twoStateGeneralMatrix_apply]
  norm_num
  constructor
  · intro ⟨_, h1⟩
    linarith
  · intro h
    exact ⟨Or.inr (by linarith), by linarith⟩

/-- Concrete witness (`m = 2`, `i₀ = 0`, `k = 2`, `p = Pi.single 1 1`) for the resolution of
Deutsch's unproven theorem paradox with `0 < 1 - α = β < 1` and strictly positive probability of
the proof existing at time `2`. -/
theorem deutsch_resolution_witness :
    ∃ (T : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (T_hat : Fin 2 → Fin 2 → Fin 2 → ℝ) (α β : ℝ),
      IsProbDist (Pi.single (1 : Fin 2) (1 : ℝ)) ∧
      (∀ j : Fin 2, T j ∈ colStochastic ℝ (Fin 2)) ∧
      IsLoopCondProb T_hat ∧
      0 < 1 - α ∧ 1 - α < 1 ∧ 1 - α = β ∧
      loopForwardMatrix T 0 2 = twoStateGeneralMatrix α β ∧
      T_hat 0 1 1 = 0 ∧ T_hat 0 1 0 = 1 ∧
      SatisfiesTV T_hat (loopForwardMatrix T 0 2) ∧
      IsProbDist (loopPathProb 0 2 (Pi.single (1 : Fin 2) (1 : ℝ)) T T_hat) ∧
      0 < ∑ π : Fin 3 → Fin 2 with π 2 = 0,
        loopPathProb 0 2 (Pi.single (1 : Fin 2) (1 : ℝ)) T T_hat π := by
  let p : Fin 2 → ℝ := Pi.single (1 : Fin 2) (1 : ℝ)
  let T : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ twoStateGeneralMatrix (1 / 2) (1 / 2)
  let T_hat : Fin 2 → Fin 2 → Fin 2 → ℝ := fun sCurr sPrev sFut ↦
    if sPrev = 0 then (if sCurr = 0 then 1 else 0)
    else if sFut = 0 then (if sCurr = 0 then 1 else 0) else (if sCurr = 1 then 1 else 0)
  have hp : IsProbDist p := isProbDist_pi_single 1
  have hT : ∀ j : Fin 2, T j ∈ colStochastic ℝ (Fin 2) := fun _ ↦
    (twoStateGeneralMatrix_mem_colStochastic_iff (1 / 2) (1 / 2)).mpr (by norm_num)
  have hT_hat : IsLoopCondProb T_hat := by
    rw [isLoopCondProb_iff]
    refine ⟨fun a b c ↦ ?_, fun b c ↦ ?_⟩
    · fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [T_hat]
    · fin_cases b <;> fin_cases c <;> simp [T_hat]
  have hT11 : T_hat 0 1 1 = 0 := by simp [T_hat]
  have hT10 : T_hat 0 1 0 = 1 := by simp [T_hat]
  have hV : loopForwardMatrix T 0 2 = twoStateGeneralMatrix (1 / 2) (1 / 2) :=
    loopForwardMatrix_zero_two T
  have hTV : SatisfiesTV T_hat (loopForwardMatrix T 0 2) := by
    rw [hV, deutsch_resolution_tv_iff hT_hat hT11 hT10]; norm_num
  have hProb := isProbDist_loopPathProb (by decide : (0 : Fin 2).succ ≤ 2) hp hT hT_hat hTV
  have hPos : 0 < ∑ π : Fin 3 → Fin 2 with π 2 = 0, loopPathProb 0 2 p T T_hat π := by
    rw [loopPathProb_marginal_k (by decide : (0 : Fin 2).succ ≤ 2) p hT T_hat 0, hV]
    simp only [Fin.sum_univ_two, twoStateGeneralMatrix_apply, prefixDist_zero]
    simp [T_hat, p]
  exact ⟨T, T_hat, 1 / 2, 1 / 2, hp, hT, hT_hat, by norm_num, by norm_num, by norm_num, hV,
    hT11, hT10, hTV, hProb, hPos⟩

end Section2_3_DeutschParadox

end Papers.arxiv_1101_1927
