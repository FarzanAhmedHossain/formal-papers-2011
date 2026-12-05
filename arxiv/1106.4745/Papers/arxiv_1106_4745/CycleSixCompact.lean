module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Satyanarayana Reddy, Shashank K Mehta,
   "Pattern polynomial graphs", arXiv:1106.4745 (v1), https://arxiv.org/abs/1106.4745. Original
   paper copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_1106_4745.CentralizerAndOrbit
public import Papers.arxiv_1106_4745.CompactGraphs
public import Papers.arxiv_1106_4745.Defs

import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import Mathlib.Analysis.Convex.Hull
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-!
# Compactness Complement Invariance and the `C_6ᶜ` Separation (`arXiv:1106.4745`, §4 Part 2)

Formalizes the complement invariance of graph compactness (`isCompactGraph_compl_iff`), the
compactness of `SimpleGraph.cycleGraph 6` via the `C_6 = K_{3,3}ᶜ` parity decomposition and
Birkhoff's theorem (`isCompactGraph_cycleGraph_six`), and the resulting counterexample
`cycleGraph_six_compl_compact_not_distanceTransitive` showing `(cycleGraph 6)ᶜ` is compact,
connected, regular, and orbit polynomial yet not distance-transitive (`main.tex:637`), under
standard Lean axioms.

## Source correspondence & errata

* `main.tex` line 637. Errata: None.
-/

public section

open scoped Matrix
open AssociationScheme

namespace Papers.arxiv_1106_4745

section ComplementAndCycleSix
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma adjMatrix_compl_real_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel Gᶜ.Adj] :
    Gᶜ.adjMatrix ℝ = allOnes V ℝ - 1 - G.adjMatrix ℝ := by
  ext u v
  rw [Matrix.sub_apply, Matrix.sub_apply, allOnes_apply, SimpleGraph.adjMatrix_apply,
    SimpleGraph.adjMatrix_apply]
  by_cases huv : u = v
  · subst huv; simp [Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne huv]; by_cases hadj : G.Adj u v
    · simp [hadj]
    · simp [hadj, show Gᶜ.Adj u v from ⟨huv, hadj⟩]

private def isoComplEquivReal (G : SimpleGraph V) : (G ≃g G) ≃ (Gᶜ ≃g Gᶜ) where
  toFun φ := ⟨φ.toEquiv, by simp [SimpleGraph.compl_adj, φ.injective.ne_iff, φ.map_adj_iff]⟩
  invFun ψ := ⟨ψ.toEquiv, fun {u v} ↦ by
    have h := ψ.map_rel_iff (a := u) (b := v)
    simp only [SimpleGraph.compl_adj, ψ.injective.ne_iff] at h
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, ne_eq, not_false_eq_true, true_and] at h
      simp [not_iff_not.mp h]⟩
  left_inv _ := RelIso.ext fun _ ↦ rfl
  right_inv _ := RelIso.ext fun _ ↦ rfl

/-- Complement invariance of compactness (`main.tex:637`): `Gᶜ` is compact iff `G` is compact. -/
theorem isCompactGraph_compl_iff (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    IsCompactGraph Gᶜ ↔ IsCompactGraph G := by
  have hset : {autPermMatrixReal ψ.toEquiv | ψ : Gᶜ ≃g Gᶜ} =
      {autPermMatrixReal φ.toEquiv | φ : G ≃g G} := by
    ext M; simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨ψ, hψ⟩ ↦ ⟨(isoComplEquivReal G).symm ψ, hψ⟩,
      fun ⟨φ, hφ⟩ ↦ ⟨isoComplEquivReal G φ, hφ⟩⟩
  have hcomm_J : ∀ M ∈ doublyStochastic ℝ V, M * allOnes V ℝ = allOnes V ℝ * M := by
    intro M hM; ext u v
    have hr := sum_row_of_mem_doublyStochastic hM u
    have hc := sum_col_of_mem_doublyStochastic hM v
    simp [Matrix.mul_apply, allOnes_apply, hr, hc]
  have hcomm_iff : ∀ M ∈ doublyStochastic ℝ V,
      (M * Gᶜ.adjMatrix ℝ = Gᶜ.adjMatrix ℝ * M ↔
        M * G.adjMatrix ℝ = G.adjMatrix ℝ * M) := by
    intro M hM
    rw [adjMatrix_compl_real_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul, hcomm_J M hM]
    constructor <;> intro h
    · exact neg_injective (add_left_cancel h)
    · rw [h]
  simp only [isCompactGraph_iff, hset]
  exact ⟨fun h M hM hG ↦ h M hM ((hcomm_iff M hM).mpr hG),
    fun h M hM hGc ↦ h M hM ((hcomm_iff M hM).mp hGc)⟩

private def evenSix (a : Fin 3) : Fin 6 := ⟨2 * a.val, by omega⟩
private def oddSix (a : Fin 3) : Fin 6 := evenSix a + 3

private def cycleSixEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6 where
  toFun := Sum.elim evenSix oddSix
  invFun x := if x.val % 2 = 0 then Sum.inl ⟨x.val / 2, by omega⟩
    else Sum.inr ⟨((x + 3).val) / 2, by omega⟩
  left_inv x := by rcases x with a | a <;> fin_cases a <;> rfl
  right_inv x := by fin_cases x <;> rfl

private lemma cycleGraph_six_even_even (a b : Fin 3) :
    ¬ (SimpleGraph.cycleGraph 6).Adj (evenSix a) (evenSix b) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma cycleGraph_six_odd_odd (a b : Fin 3) :
    ¬ (SimpleGraph.cycleGraph 6).Adj (oddSix a) (oddSix b) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma cycleGraph_six_even_odd (a b : Fin 3) :
    (SimpleGraph.cycleGraph 6).Adj (evenSix a) (oddSix b) ↔ a ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma cycleGraph_six_odd_even (a b : Fin 3) :
    (SimpleGraph.cycleGraph 6).Adj (oddSix a) (evenSix b) ↔ a ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

private def liftEvenSix (σ : Equiv.Perm (Fin 3)) :
    SimpleGraph.cycleGraph 6 ≃g SimpleGraph.cycleGraph 6 where
  toEquiv := cycleSixEquiv.symm.trans ((Equiv.sumCongr σ σ).trans cycleSixEquiv)
  map_rel_iff' := fun {u v} ↦ by
    obtain ⟨x, rfl⟩ := cycleSixEquiv.surjective u
    obtain ⟨y, rfl⟩ := cycleSixEquiv.surjective v
    change (SimpleGraph.cycleGraph 6).Adj
      (cycleSixEquiv (Equiv.sumCongr σ σ (cycleSixEquiv.symm (cycleSixEquiv x))))
      (cycleSixEquiv (Equiv.sumCongr σ σ (cycleSixEquiv.symm (cycleSixEquiv y)))) ↔
      (SimpleGraph.cycleGraph 6).Adj (cycleSixEquiv x) (cycleSixEquiv y)
    rw [cycleSixEquiv.symm_apply_apply x, cycleSixEquiv.symm_apply_apply y]
    rcases x with a | a <;> rcases y with b | b
    · change (SimpleGraph.cycleGraph 6).Adj (evenSix (σ a)) (evenSix (σ b)) ↔
        (SimpleGraph.cycleGraph 6).Adj (evenSix a) (evenSix b)
      simp [cycleGraph_six_even_even]
    · change (SimpleGraph.cycleGraph 6).Adj (evenSix (σ a)) (oddSix (σ b)) ↔
        (SimpleGraph.cycleGraph 6).Adj (evenSix a) (oddSix b)
      simp [cycleGraph_six_even_odd]
    · change (SimpleGraph.cycleGraph 6).Adj (oddSix (σ a)) (evenSix (σ b)) ↔
        (SimpleGraph.cycleGraph 6).Adj (oddSix a) (evenSix b)
      simp [cycleGraph_six_odd_even]
    · change (SimpleGraph.cycleGraph 6).Adj (oddSix (σ a)) (oddSix (σ b)) ↔
        (SimpleGraph.cycleGraph 6).Adj (oddSix a) (oddSix b)
      simp [cycleGraph_six_odd_odd]

private def liftOddSix (σ : Equiv.Perm (Fin 3)) :
    SimpleGraph.cycleGraph 6 ≃g SimpleGraph.cycleGraph 6 where
  toEquiv := (liftEvenSix σ).toEquiv.trans (Equiv.addRight (3 : Fin 6))
  map_rel_iff' := fun {u v} ↦ by
    have hadd : ∀ x y : Fin 6,
        (SimpleGraph.cycleGraph 6).Adj (x + 3) (y + 3) ↔ (SimpleGraph.cycleGraph 6).Adj x y := by
      intro x y; simp [SimpleGraph.cycleGraph_adj]
    simpa [Equiv.trans_apply, Equiv.coe_addRight] using
      (hadd _ _).trans ((liftEvenSix σ).map_rel_iff)

/-- The `6`-cycle `cycleGraph 6` is compact (`main.tex:637`). -/
theorem isCompactGraph_cycleGraph_six : IsCompactGraph (SimpleGraph.cycleGraph 6) := by
  rw [isCompactGraph_iff]
  intro M hM hcomm
  let A : Matrix (Fin 6) (Fin 6) ℝ := (SimpleGraph.cycleGraph 6).adjMatrix ℝ
  let τ₁ : Equiv.Perm (Fin 6) := Equiv.addRight (1 : Fin 6)
  let τ₅ : Equiv.Perm (Fin 6) := Equiv.addRight (5 : Fin 6)
  let r₃ : Equiv.Perm (Fin 6) := Equiv.addRight (3 : Fin 6)
  let P₁ := autPermMatrixReal τ₁
  let P₅ := autPermMatrixReal τ₅
  have hA_eq : A = P₁ + P₅ := by
    have hadj : ∀ u v : Fin 6,
        (SimpleGraph.cycleGraph 6).Adj u v ↔ v + 1 = u ∨ v + 5 = u := by decide
    have hdisj : ∀ u v : Fin 6, ¬ (v + 1 = u ∧ v + 5 = u) := by decide
    ext u v
    dsimp only [A, P₁, P₅]
    rw [Matrix.add_apply, SimpleGraph.adjMatrix_apply, autPermMatrixReal_apply,
      autPermMatrixReal_apply]
    have hτ₁ : τ₁ v = v + 1 := rfl
    have hτ₅ : τ₅ v = v + 5 := rfl
    rw [hτ₁, hτ₅]
    by_cases h1 : v + 1 = u <;> by_cases h5 : v + 5 = u
    · exact False.elim (hdisj u v ⟨h1, h5⟩)
    · simp [hadj, h1, h5]
    · simp [hadj, h1, h5]
    · simp [hadj, h1, h5]
  have hA3 : A ^ 3 - (3 : ℝ) • A = (2 : ℝ) • autPermMatrixReal r₃ := by
    have h51v : (5 : Fin 6) + 1 = 0 := by decide
    have h15v : (1 : Fin 6) + 5 = 0 := by decide
    have h13v : (1 : Fin 6) + (1 + 1) = 3 := by decide
    have h53v : (5 : Fin 6) + (5 + 5) = 3 := by decide
    have h15 : P₁ * P₅ = 1 := by
      change autPermMatrixReal τ₁ * autPermMatrixReal τ₅ = 1
      rw [← autPermMatrixReal_mul, show τ₁ * τ₅ = 1 from Equiv.ext fun x ↦ by
        change (x + 5) + 1 = x; rw [add_assoc, h51v, add_zero], autPermMatrixReal_one]
    have h51 : P₅ * P₁ = 1 := by
      change autPermMatrixReal τ₅ * autPermMatrixReal τ₁ = 1
      rw [← autPermMatrixReal_mul, show τ₅ * τ₁ = 1 from Equiv.ext fun x ↦ by
        change (x + 1) + 5 = x; rw [add_assoc, h15v, add_zero], autPermMatrixReal_one]
    have h13 : P₁ * P₁ * P₁ = autPermMatrixReal r₃ := by
      change autPermMatrixReal τ₁ * autPermMatrixReal τ₁ * autPermMatrixReal τ₁ =
        autPermMatrixReal r₃
      rw [← autPermMatrixReal_mul, ← autPermMatrixReal_mul, show τ₁ * τ₁ * τ₁ = r₃ from
        Equiv.ext fun x ↦ by
          change ((x + 1) + 1) + 1 = x + 3; rw [add_assoc, add_assoc, h13v]]
    have h53 : P₅ * P₅ * P₅ = autPermMatrixReal r₃ := by
      change autPermMatrixReal τ₅ * autPermMatrixReal τ₅ * autPermMatrixReal τ₅ =
        autPermMatrixReal r₃
      rw [← autPermMatrixReal_mul, ← autPermMatrixReal_mul, show τ₅ * τ₅ * τ₅ = r₃ from
        Equiv.ext fun x ↦ by
          change ((x + 5) + 5) + 5 = x + 3; rw [add_assoc, add_assoc, h53v]]
    have hA2 : A ^ 2 = P₁ * P₁ + (2 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) + P₅ * P₅ := by
      rw [sq, hA_eq, add_mul, mul_add, mul_add, h15, h51]
      module
    have hpow3 : A ^ 3 = (3 : ℝ) • A + (2 : ℝ) • autPermMatrixReal r₃ := by
      rw [pow_succ, hA2, hA_eq]
      simp only [add_mul, mul_add, smul_mul_assoc, one_mul]
      rw [h13, h53, Matrix.mul_assoc, Matrix.mul_assoc, h15, h51, mul_one, mul_one]
      module
    rw [hpow3, add_sub_cancel_left]
  have hcomm_r₃ : M * autPermMatrixReal r₃ = autPermMatrixReal r₃ * M := by
    have hcomm3 : M * A ^ 3 = A ^ 3 * M := by
      have hA3_eq : A ^ 3 = A * A * A := by rw [pow_succ, pow_succ, pow_one]
      calc M * A ^ 3 = M * (A * A * A) := by rw [hA3_eq]
        _ = ((M * A) * A) * A := by simp only [Matrix.mul_assoc]
        _ = ((A * M) * A) * A := by rw [hcomm]
        _ = A * ((M * A) * A) := by simp only [Matrix.mul_assoc]
        _ = A * ((A * M) * A) := by rw [hcomm]
        _ = A * (A * (M * A)) := by simp only [Matrix.mul_assoc]
        _ = A * (A * (A * M)) := by rw [hcomm]
        _ = (A * A * A) * M := by simp only [Matrix.mul_assoc]
        _ = A ^ 3 * M := by rw [hA3_eq]
    have h2 : M * ((2 : ℝ) • autPermMatrixReal r₃) = ((2 : ℝ) • autPermMatrixReal r₃) * M := by
      rw [← hA3, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hcomm3, hcomm]
    rw [Matrix.mul_smul, Matrix.smul_mul] at h2
    exact smul_right_injective (Matrix (Fin 6) (Fin 6) ℝ) (by norm_num : (2 : ℝ) ≠ 0) h2
  have hshift : ∀ i j : Fin 6, M (i + 3) (j + 3) = M i j := fun i j ↦ by
    have h := (autPermMatrixReal_mul_eq_mul_iff.mp hcomm_r₃.symm) i j
    simpa [r₃] using h
  let E : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a b ↦ M (evenSix a) (evenSix b)
  let X : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a b ↦ M (evenSix a) (oddSix b)
  have hodd_odd : ∀ a b : Fin 3, M (oddSix a) (oddSix b) = E a b := fun a b ↦ hshift _ _
  have hodd_even : ∀ a b : Fin 3, M (oddSix a) (evenSix b) = X a b := fun a b ↦ by
    have h := hshift (evenSix a) (oddSix b)
    have hod : oddSix b + 3 = evenSix b := by fin_cases b <;> rfl
    rwa [hod] at h
  have h_eo_ne : ∀ c b : Fin 3, evenSix c ≠ oddSix b := by decide
  have h_oe_ne : ∀ c b : Fin 3, oddSix c ≠ evenSix b := by decide
  have h_ee_inj : ∀ c b : Fin 3, evenSix c = evenSix b ↔ c = b := by decide
  have h_oo_inj : ∀ c b : Fin 3, oddSix c = oddSix b ↔ c = b := by decide
  have hA_even : ∀ u : Fin 6, ∀ a : Fin 3,
      (M * A) u (evenSix a) = (∑ c : Fin 3, M u (oddSix c)) - M u (oddSix a) := fun u a ↦ by
    rw [SimpleGraph.mul_adjMatrix_apply]
    have hnf : (SimpleGraph.cycleGraph 6).neighborFinset (evenSix a) =
        Finset.image oddSix (Finset.univ.erase a) := by
      ext w; obtain ⟨x, rfl⟩ := cycleSixEquiv.surjective w
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
      rcases x with b | b
      · change (SimpleGraph.cycleGraph 6).Adj (evenSix a) (evenSix b) ↔
          ∃ c ∈ Finset.univ.erase a, oddSix c = evenSix b
        simp [cycleGraph_six_even_even, h_oe_ne]
      · change (SimpleGraph.cycleGraph 6).Adj (evenSix a) (oddSix b) ↔
          ∃ c ∈ Finset.univ.erase a, oddSix c = oddSix b
        simp [cycleGraph_six_even_odd, h_oo_inj, eq_comm]
    rw [hnf, Finset.sum_image (fun c₁ _ c₂ _ h ↦ (h_oo_inj c₁ c₂).mp h)]
    rw [← Finset.add_sum_erase Finset.univ (fun c ↦ M u (oddSix c)) (Finset.mem_univ a)]
    ring
  have hA_odd : ∀ u : Fin 6, ∀ a : Fin 3,
      (M * A) u (oddSix a) = (∑ c : Fin 3, M u (evenSix c)) - M u (evenSix a) := fun u a ↦ by
    rw [SimpleGraph.mul_adjMatrix_apply]
    have hnf : (SimpleGraph.cycleGraph 6).neighborFinset (oddSix a) =
        Finset.image evenSix (Finset.univ.erase a) := by
      ext w; obtain ⟨x, rfl⟩ := cycleSixEquiv.surjective w
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
      rcases x with b | b
      · change (SimpleGraph.cycleGraph 6).Adj (oddSix a) (evenSix b) ↔
          ∃ c ∈ Finset.univ.erase a, evenSix c = evenSix b
        simp [cycleGraph_six_odd_even, h_ee_inj, eq_comm]
      · change (SimpleGraph.cycleGraph 6).Adj (oddSix a) (oddSix b) ↔
          ∃ c ∈ Finset.univ.erase a, evenSix c = oddSix b
        simp [cycleGraph_six_odd_odd, h_eo_ne]
    rw [hnf, Finset.sum_image (fun c₁ _ c₂ _ h ↦ (h_ee_inj c₁ c₂).mp h)]
    rw [← Finset.add_sum_erase Finset.univ (fun c ↦ M u (evenSix c)) (Finset.mem_univ a)]
    ring
  have hMA_even : ∀ a : Fin 3, ∀ v : Fin 6,
      (A * M) (evenSix a) v = (∑ c : Fin 3, M (oddSix c) v) - M (oddSix a) v := fun a v ↦ by
    rw [SimpleGraph.adjMatrix_mul_apply]
    have hnf : (SimpleGraph.cycleGraph 6).neighborFinset (evenSix a) =
        Finset.image oddSix (Finset.univ.erase a) := by
      ext w; obtain ⟨x, rfl⟩ := cycleSixEquiv.surjective w
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
      rcases x with b | b
      · change (SimpleGraph.cycleGraph 6).Adj (evenSix a) (evenSix b) ↔
          ∃ c ∈ Finset.univ.erase a, oddSix c = evenSix b
        simp [cycleGraph_six_even_even, h_oe_ne]
      · change (SimpleGraph.cycleGraph 6).Adj (evenSix a) (oddSix b) ↔
          ∃ c ∈ Finset.univ.erase a, oddSix c = oddSix b
        simp [cycleGraph_six_even_odd, h_oo_inj, eq_comm]
    rw [hnf, Finset.sum_image (fun c₁ _ c₂ _ h ↦ (h_oo_inj c₁ c₂).mp h)]
    rw [← Finset.add_sum_erase Finset.univ (fun c ↦ M (oddSix c) v) (Finset.mem_univ a)]
    ring
  have hE_sum : ∀ a b : Fin 3, ∑ c : Fin 3, E a c = ∑ c : Fin 3, E c b := fun a b ↦ by
    have h := congr_fun (congr_fun hcomm (evenSix a)) (oddSix b)
    rw [hA_odd, hMA_even] at h
    simp_rw [hodd_odd] at h
    simp only [E, Matrix.of_apply] at h ⊢
    linarith
  have hX_sum : ∀ a b : Fin 3, ∑ c : Fin 3, X a c = ∑ c : Fin 3, X c b := fun a b ↦ by
    have h := congr_fun (congr_fun hcomm (evenSix a)) (evenSix b)
    rw [hA_even, hMA_even] at h
    simp_rw [hodd_even] at h
    simp only [X, Matrix.of_apply] at h ⊢
    linarith
  let α : ℝ := ∑ c : Fin 3, E 0 c
  let β : ℝ := ∑ c : Fin 3, X 0 c
  have hE_row : ∀ a : Fin 3, ∑ c : Fin 3, E a c = α := fun a ↦
    (hE_sum a 0).trans (hE_sum 0 0).symm
  have hE_col : ∀ b : Fin 3, ∑ c : Fin 3, E c b = α := fun b ↦ (hE_sum 0 b).symm
  have hX_row : ∀ a : Fin 3, ∑ c : Fin 3, X a c = β := fun a ↦
    (hX_sum a 0).trans (hX_sum 0 0).symm
  have hX_col : ∀ b : Fin 3, ∑ c : Fin 3, X c b = β := fun b ↦ (hX_sum 0 b).symm
  have hα_nn : 0 ≤ α := Finset.sum_nonneg fun c _ ↦ nonneg_of_mem_doublyStochastic hM
  have hβ_nn : 0 ≤ β := Finset.sum_nonneg fun c _ ↦ nonneg_of_mem_doublyStochastic hM
  have hαβ : α + β = 1 := by
    have hr := sum_row_of_mem_doublyStochastic hM (evenSix 0)
    rw [← Equiv.sum_comp cycleSixEquiv, Fintype.sum_sum_type] at hr
    simpa [cycleSixEquiv, α, β, E, X] using hr
  have hE_decomp : ∃ cE : Equiv.Perm (Fin 3) → ℝ,
      (∀ σ, 0 ≤ cE σ) ∧ ∑ σ, cE σ = α ∧ ∑ σ, cE σ • autPermMatrixReal σ = E := by
    rcases eq_or_lt_of_le hα_nn with h0 | hpos
    · refine ⟨0, fun _ ↦ le_rfl, by simp [← h0], ?_⟩
      ext a b; simp only [Matrix.zero_apply, Matrix.sum_apply, Pi.zero_apply, zero_smul,
        Finset.sum_const_zero]
      have hsum0 : ∑ c : Fin 3, E a c = 0 := (hE_row a).trans h0.symm
      exact ((Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦
        nonneg_of_mem_doublyStochastic hM).mp hsum0 b (Finset.mem_univ b)).symm
    · have hEds : α⁻¹ • E ∈ doublyStochastic ℝ (Fin 3) := by
        rw [mem_doublyStochastic_iff_sum]
        refine ⟨fun a b ↦ mul_nonneg (inv_nonneg.mpr hα_nn)
          (nonneg_of_mem_doublyStochastic hM), fun a ↦ ?_, fun b ↦ ?_⟩
        · simp [← Finset.mul_sum, hE_row a, inv_mul_cancel₀ hpos.ne']
        · simp [← Finset.mul_sum, hE_col b, inv_mul_cancel₀ hpos.ne']
      obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hEds
      refine ⟨fun σ ↦ α * w σ⁻¹, fun σ ↦ mul_nonneg hα_nn (hw_nn σ⁻¹), ?_, ?_⟩
      · rw [← Finset.mul_sum,
          Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin 3))) (fun σ ↦ w σ⁻¹) w fun _ ↦ rfl,
          hw_sum, mul_one]
      · have hsmul : ∑ σ : Equiv.Perm (Fin 3), w σ⁻¹ • autPermMatrixReal σ = α⁻¹ • E := by
          rw [← hw_eq]
          exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin 3)))
            (fun σ ↦ w σ⁻¹ • autPermMatrixReal σ) (fun σ ↦ w σ • σ.permMatrix ℝ)
            fun σ ↦ by rw [autPermMatrixReal_def]; rfl
        calc ∑ σ : Equiv.Perm (Fin 3), (α * w σ⁻¹) • autPermMatrixReal σ
            = α • ∑ σ : Equiv.Perm (Fin 3), w σ⁻¹ • autPermMatrixReal σ := by
              rw [Finset.smul_sum]; simp_rw [smul_smul]
          _ = α • (α⁻¹ • E) := by rw [hsmul]
          _ = E := by rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have hX_decomp : ∃ cX : Equiv.Perm (Fin 3) → ℝ,
      (∀ σ, 0 ≤ cX σ) ∧ ∑ σ, cX σ = β ∧ ∑ σ, cX σ • autPermMatrixReal σ = X := by
    rcases eq_or_lt_of_le hβ_nn with h0 | hpos
    · refine ⟨0, fun _ ↦ le_rfl, by simp [← h0], ?_⟩
      ext a b; simp only [Matrix.zero_apply, Matrix.sum_apply, Pi.zero_apply, zero_smul,
        Finset.sum_const_zero]
      have hsum0 : ∑ c : Fin 3, X a c = 0 := (hX_row a).trans h0.symm
      exact ((Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦
        nonneg_of_mem_doublyStochastic hM).mp hsum0 b (Finset.mem_univ b)).symm
    · have hXds : β⁻¹ • X ∈ doublyStochastic ℝ (Fin 3) := by
        rw [mem_doublyStochastic_iff_sum]
        refine ⟨fun a b ↦ mul_nonneg (inv_nonneg.mpr hβ_nn)
          (nonneg_of_mem_doublyStochastic hM), fun a ↦ ?_, fun b ↦ ?_⟩
        · simp [← Finset.mul_sum, hX_row a, inv_mul_cancel₀ hpos.ne']
        · simp [← Finset.mul_sum, hX_col b, inv_mul_cancel₀ hpos.ne']
      obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hXds
      refine ⟨fun σ ↦ β * w σ⁻¹, fun σ ↦ mul_nonneg hβ_nn (hw_nn σ⁻¹), ?_, ?_⟩
      · rw [← Finset.mul_sum,
          Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin 3))) (fun σ ↦ w σ⁻¹) w fun _ ↦ rfl,
          hw_sum, mul_one]
      · have hsmul : ∑ σ : Equiv.Perm (Fin 3), w σ⁻¹ • autPermMatrixReal σ = β⁻¹ • X := by
          rw [← hw_eq]
          exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin 3)))
            (fun σ ↦ w σ⁻¹ • autPermMatrixReal σ) (fun σ ↦ w σ • σ.permMatrix ℝ)
            fun σ ↦ by rw [autPermMatrixReal_def]; rfl
        calc ∑ σ : Equiv.Perm (Fin 3), (β * w σ⁻¹) • autPermMatrixReal σ
            = β • ∑ σ : Equiv.Perm (Fin 3), w σ⁻¹ • autPermMatrixReal σ := by
              rw [Finset.smul_sum]; simp_rw [smul_smul]
          _ = β • (β⁻¹ • X) := by rw [hsmul]
          _ = X := by rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  obtain ⟨cE, hcE_nn, hcE_sum, hcE_eq⟩ := hE_decomp
  obtain ⟨cX, hcX_nn, hcX_sum, hcX_eq⟩ := hX_decomp
  let w : Equiv.Perm (Fin 3) ⊕ Equiv.Perm (Fin 3) → ℝ := Sum.elim cE cX
  let z : Equiv.Perm (Fin 3) ⊕ Equiv.Perm (Fin 3) → Matrix (Fin 6) (Fin 6) ℝ :=
    Sum.elim (fun σ ↦ autPermMatrixReal (liftEvenSix σ).toEquiv)
      (fun σ ↦ autPermMatrixReal (liftOddSix σ).toEquiv)
  refine mem_convexHull_of_exists_fintype w z
    (fun s ↦ by rcases s with σ | σ <;> [exact hcE_nn σ; exact hcX_nn σ])
    (by simp [w, Fintype.sum_sum_type, hcE_sum, hcX_sum, hαβ])
    (fun s ↦ by rcases s with σ | σ <;> [exact ⟨liftEvenSix σ, rfl⟩; exact ⟨liftOddSix σ, rfl⟩]) ?_
  rw [Fintype.sum_sum_type]
  ext u v
  obtain ⟨x, rfl⟩ := cycleSixEquiv.surjective u
  obtain ⟨y, rfl⟩ := cycleSixEquiv.surjective v
  have hinv_even : ∀ b : Fin 3, cycleSixEquiv.symm (evenSix b) = Sum.inl b :=
    fun b ↦ cycleSixEquiv.symm_apply_apply (Sum.inl b)
  have hinv_odd : ∀ b : Fin 3, cycleSixEquiv.symm (oddSix b) = Sum.inr b :=
    fun b ↦ cycleSixEquiv.symm_apply_apply (Sum.inr b)
  have hlift_even_e : ∀ σ a, (liftEvenSix σ) (evenSix a) = evenSix (σ a) := fun σ a ↦ by
    change cycleSixEquiv (Equiv.sumCongr σ σ (cycleSixEquiv.symm (evenSix a))) = evenSix (σ a)
    rw [hinv_even]; rfl
  have hlift_even_o : ∀ σ a, (liftEvenSix σ) (oddSix a) = oddSix (σ a) := fun σ a ↦ by
    change cycleSixEquiv (Equiv.sumCongr σ σ (cycleSixEquiv.symm (oddSix a))) = oddSix (σ a)
    rw [hinv_odd]; rfl
  have hlift_odd_e : ∀ σ a, (liftOddSix σ) (evenSix a) = oddSix (σ a) := fun σ a ↦ by
    change (liftEvenSix σ) (evenSix a) + 3 = oddSix (σ a)
    rw [hlift_even_e]; rfl
  have hlift_odd_o : ∀ σ a, (liftOddSix σ) (oddSix a) = evenSix (σ a) := fun σ a ↦ by
    change (liftEvenSix σ) (oddSix a) + 3 = evenSix (σ a)
    rw [hlift_even_o]; change (evenSix (σ a) + 3) + 3 = evenSix (σ a)
    rw [add_assoc]
    have h33 : (3 : Fin 6) + 3 = 0 := by decide
    rw [h33, add_zero]
  have hEE : ∀ σ : Equiv.Perm (Fin 3), ∀ a b : Fin 3,
      autPermMatrixReal (liftEvenSix σ).toEquiv (evenSix a) (evenSix b) =
        autPermMatrixReal σ a b := fun σ a b ↦ by
    rw [autPermMatrixReal_apply, autPermMatrixReal_apply]
    change (if (liftEvenSix σ) (evenSix b) = evenSix a then (1 : ℝ) else 0) =
      if σ b = a then 1 else 0
    rw [hlift_even_e]
    refine if_congr (h_ee_inj _ _) rfl rfl
  have hEO : ∀ σ : Equiv.Perm (Fin 3), ∀ a b : Fin 3,
      autPermMatrixReal (liftEvenSix σ).toEquiv (oddSix a) (oddSix b) =
        autPermMatrixReal σ a b := fun σ a b ↦ by
    rw [autPermMatrixReal_apply, autPermMatrixReal_apply]
    change (if (liftEvenSix σ) (oddSix b) = oddSix a then (1 : ℝ) else 0) =
      if σ b = a then 1 else 0
    rw [hlift_even_o]
    refine if_congr (h_oo_inj _ _) rfl rfl
  have hEO0 : ∀ σ : Equiv.Perm (Fin 3), ∀ a b : Fin 3,
      autPermMatrixReal (liftEvenSix σ).toEquiv (evenSix a) (oddSix b) = 0 := fun σ a b ↦ by
    rw [autPermMatrixReal_apply]
    change (if (liftEvenSix σ) (oddSix b) = evenSix a then (1 : ℝ) else 0) = 0
    rw [hlift_even_o]; split_ifs with h
    · exact absurd h (h_oe_ne _ _)
    · rfl
  have hOE0 : ∀ σ : Equiv.Perm (Fin 3), ∀ a b : Fin 3,
      autPermMatrixReal (liftEvenSix σ).toEquiv (oddSix a) (evenSix b) = 0 := fun σ a b ↦ by
    rw [autPermMatrixReal_apply]
    change (if (liftEvenSix σ) (evenSix b) = oddSix a then (1 : ℝ) else 0) = 0
    rw [hlift_even_e]; split_ifs with h
    · exact absurd h (h_eo_ne _ _)
    · rfl
  have hXEE0 : ∀ σ : Equiv.Perm (Fin 3), ∀ a b : Fin 3,
      autPermMatrixReal (liftOddSix σ).toEquiv (evenSix a) (evenSix b) = 0 := fun σ a b ↦ by
    rw [autPermMatrixReal_apply]
    change (if (liftOddSix σ) (evenSix b) = evenSix a then (1 : ℝ) else 0) = 0
    rw [hlift_odd_e]; split_ifs with h
    · exact absurd h (h_oe_ne _ _)
    · rfl
  have hXOO0 : ∀ σ : Equiv.Perm (Fin 3), ∀ a b : Fin 3,
      autPermMatrixReal (liftOddSix σ).toEquiv (oddSix a) (oddSix b) = 0 := fun σ a b ↦ by
    rw [autPermMatrixReal_apply]
    change (if (liftOddSix σ) (oddSix b) = oddSix a then (1 : ℝ) else 0) = 0
    rw [hlift_odd_o]; split_ifs with h
    · exact absurd h (h_eo_ne _ _)
    · rfl
  have hXEO : ∀ σ : Equiv.Perm (Fin 3), ∀ a b : Fin 3,
      autPermMatrixReal (liftOddSix σ).toEquiv (evenSix a) (oddSix b) =
        autPermMatrixReal σ a b := fun σ a b ↦ by
    rw [autPermMatrixReal_apply, autPermMatrixReal_apply]
    change (if (liftOddSix σ) (oddSix b) = evenSix a then (1 : ℝ) else 0) =
      if σ b = a then 1 else 0
    rw [hlift_odd_o]
    refine if_congr (h_ee_inj _ _) rfl rfl
  have hXOE : ∀ σ : Equiv.Perm (Fin 3), ∀ a b : Fin 3,
      autPermMatrixReal (liftOddSix σ).toEquiv (oddSix a) (evenSix b) =
        autPermMatrixReal σ a b := fun σ a b ↦ by
    rw [autPermMatrixReal_apply, autPermMatrixReal_apply]
    change (if (liftOddSix σ) (evenSix b) = oddSix a then (1 : ℝ) else 0) =
      if σ b = a then 1 else 0
    rw [hlift_odd_e]
    refine if_congr (h_oo_inj _ _) rfl rfl
  rcases x with a | a <;> rcases y with b | b <;>
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, w, z,
      Sum.elim_inl, Sum.elim_inr, cycleSixEquiv, Equiv.coe_fn_mk]
  · simp only [hEE, hXEE0, mul_zero, Finset.sum_const_zero, add_zero]
    have hEab := congr_fun (congr_fun hcE_eq a) b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E, Matrix.of_apply] at hEab
    exact hEab
  · simp only [hEO0, hXEO, mul_zero, Finset.sum_const_zero, zero_add]
    have hXab := congr_fun (congr_fun hcX_eq a) b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, X, Matrix.of_apply] at hXab
    exact hXab
  · simp only [hOE0, hXOE, mul_zero, Finset.sum_const_zero, zero_add]
    have hXab := congr_fun (congr_fun hcX_eq a) b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, X, Matrix.of_apply] at hXab
    exact hXab.trans (hodd_even a b).symm
  · simp only [hEO, hXOO0, mul_zero, Finset.sum_const_zero, add_zero]
    have hEab := congr_fun (congr_fun hcE_eq a) b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E, Matrix.of_apply] at hEab
    exact hEab.trans (hodd_odd a b).symm

/-- `(cycleGraph 6)ᶜ` is compact, connected, regular, and orbit polynomial, yet not
distance-transitive (`main.tex:637`). -/
theorem cycleGraph_six_compl_compact_not_distanceTransitive :
    IsCompactGraph (SimpleGraph.cycleGraph 6)ᶜ ∧
      (SimpleGraph.cycleGraph 6)ᶜ.Connected ∧
      (∃ k : ℕ, (SimpleGraph.cycleGraph 6)ᶜ.IsRegularOfDegree k) ∧
      IsOrbitPolynomial (SimpleGraph.cycleGraph 6)ᶜ ∧
      ¬ (SimpleGraph.cycleGraph 6)ᶜ.IsDistanceTransitive := by
  have hcomp : IsCompactGraph (SimpleGraph.cycleGraph 6)ᶜ :=
    (isCompactGraph_compl_iff (SimpleGraph.cycleGraph 6)).mpr isCompactGraph_cycleGraph_six
  have hconn : (SimpleGraph.cycleGraph 6)ᶜ.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h0 : ∀ x : Fin 6, (SimpleGraph.cycleGraph 6)ᶜ.Reachable 0 x := fun x ↦ by
      fin_cases x
      · exact SimpleGraph.Reachable.refl 0
      · exact (SimpleGraph.Adj.reachable (by decide : (SimpleGraph.cycleGraph 6)ᶜ.Adj 0 4)).trans
          (SimpleGraph.Adj.reachable (by decide : (SimpleGraph.cycleGraph 6)ᶜ.Adj 4 1))
      · exact SimpleGraph.Adj.reachable (by decide : (SimpleGraph.cycleGraph 6)ᶜ.Adj 0 2)
      · exact SimpleGraph.Adj.reachable (by decide : (SimpleGraph.cycleGraph 6)ᶜ.Adj 0 3)
      · exact SimpleGraph.Adj.reachable (by decide : (SimpleGraph.cycleGraph 6)ᶜ.Adj 0 4)
      · exact (SimpleGraph.Adj.reachable (by decide : (SimpleGraph.cycleGraph 6)ᶜ.Adj 0 2)).trans
          (SimpleGraph.Adj.reachable (by decide : (SimpleGraph.cycleGraph 6)ᶜ.Adj 2 5))
    exact (h0 u).symm.trans (h0 v)
  have hreg : (SimpleGraph.cycleGraph 6)ᶜ.IsRegularOfDegree 3 := fun v ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    fin_cases v <;> decide
  have hOP : IsOrbitPolynomial (SimpleGraph.cycleGraph 6)ᶜ :=
    isOrbitPolynomial_of_isCompactGraph hcomp hconn ⟨3, hreg⟩
  have hnotDT : ¬ (SimpleGraph.cycleGraph 6)ᶜ.IsDistanceTransitive := fun hdt ↦ by
    have hed02 : (SimpleGraph.cycleGraph 6)ᶜ.edist 0 2 = 1 :=
      SimpleGraph.edist_eq_one_iff_adj.mpr (by decide)
    have hed03 : (SimpleGraph.cycleGraph 6)ᶜ.edist 0 3 = 1 :=
      SimpleGraph.edist_eq_one_iff_adj.mpr (by decide)
    obtain ⟨φ, hφ0, hφ2⟩ := hdt.2 (hed02.trans hed03.symm)
    have h04 : (SimpleGraph.cycleGraph 6)ᶜ.Adj 0 (φ 4) := by
      rw [← hφ0]; exact φ.map_rel_iff.mpr (by decide)
    have h34 : (SimpleGraph.cycleGraph 6)ᶜ.Adj 3 (φ 4) := by
      rw [← hφ2]; exact φ.map_rel_iff.mpr (by decide)
    have hnone : ∀ w : Fin 6,
        ¬ ((SimpleGraph.cycleGraph 6)ᶜ.Adj 0 w ∧ (SimpleGraph.cycleGraph 6)ᶜ.Adj 3 w) := by
      decide
    exact hnone (φ 4) ⟨h04, h34⟩
  exact ⟨hcomp, hconn, ⟨3, hreg⟩, hOP, hnotDT⟩

end ComplementAndCycleSix

end Papers.arxiv_1106_4745
