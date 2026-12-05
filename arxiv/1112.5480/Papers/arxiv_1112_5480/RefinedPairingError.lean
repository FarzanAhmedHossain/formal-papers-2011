module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wang, "A Posteriori Error Estimates for
   Energy-Based Quasicontinuum Approximations of a Periodic Chain", arXiv:1112.5480 (v1),
   https://arxiv.org/abs/1112.5480. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1112_5480.RefinedMesh

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Common-Refinement vs. Atomistic Pairing Error (Lemma 2)

Formalizes the non-aligned QC boundary-node index set `K_U`, modular separation and injectivity
on `K_U`, Lemma 2 (Section 3.3, lines 1054–1131), Remark 1 (exactness for aligned meshes), and the
`C⁰` regularity counterexample from Hao Wang, *A Posteriori Error Estimates for Energy-Based
Quasicontinuum Approximations of a Periodic Chain* (`arXiv:1112.5480v1`, Section 3.3, lines
1054–1131), under standard Lean axioms.

## Main declarations

* `QCMesh.isNodeAtomAligned`, `isNodeAtomAligned_iff_nodeAtomFrac_eq_zero`, `nonAlignedQCNodes`,
  `injOn_nodeAtomIndex_mod_nonAlignedQCNodes`, `injOn_nodeAtomIndex_nonAlignedQCNodes`.
* `abs_refinedPairing_sub_atomExtPairing_le`,
  `refinedPairing_eq_atomExtPairing_of_nonAlignedQCNodes_empty`,
  `lemmaResGraExEn1_continuous_counterexample`.

## Source correspondence

* `APosteriori.tex` (`arXiv:1112.5480v1`), Section 3.3,
  Lemma 2 (lines 1054–1131) and Remark 1 (line 1120).

## Formalization Notes

* `lemmaResGraExEn1_continuous_counterexample` refutes the literal `f, v ∈ C⁰(ℝ)` regularity
  stated in Lemma 2 (`APosteriori.tex` line 1056); `abs_refinedPairing_sub_atomExtPairing_le`
  formalizes the repaired statement under `f, v ∈ P₁(T^ε)` with `M.AtomInteriorAligned` explicit.
-/

public section

noncomputable section

namespace Papers.arxiv_1112_5480

open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal NNReal Interval Topology

private lemma sum_weighted_abs_mul_le {ι : Type*} (S : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i) (a b : ι → ℝ) :
    ∑ i ∈ S, w i * |a i| * |b i| ≤
      Real.sqrt (∑ i ∈ S, w i * a i ^ 2) * Real.sqrt (∑ i ∈ S, w i * b i ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _))]
  refine (Real.sqrt_sq (Finset.sum_nonneg fun i hi ↦
    mul_nonneg (mul_nonneg (hw i hi) (abs_nonneg _)) (abs_nonneg _))).symm.trans_le
    (Real.sqrt_le_sqrt ?_)
  have hraw := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun i ↦ Real.sqrt (w i) * |a i|) (fun i ↦ Real.sqrt (w i) * |b i|)
  have hl : (∑ i ∈ S, (Real.sqrt (w i) * |a i|) * (Real.sqrt (w i) * |b i|)) =
      ∑ i ∈ S, w i * |a i| * |b i| := Finset.sum_congr rfl fun i hi ↦ by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw i hi), mul_assoc]
  have hr : ∀ q : ι → ℝ, (∑ i ∈ S, (Real.sqrt (w i) * |q i|) ^ 2) = ∑ i ∈ S, w i * q i ^ 2 :=
    fun q ↦ Finset.sum_congr rfl fun i hi ↦ by rw [mul_pow, Real.sq_sqrt (hw i hi), sq_abs]
  rwa [hl, hr a, hr b] at hraw

/-- Predicate asserting that QC mesh node `M.nodes k` lies on the atomistic lattice `ε ℤ`. -/
def QCMesh.isNodeAtomAligned {N : ℕ} (M : QCMesh N) (k : Fin (M.K + 1)) : Prop :=
  ∃ ℓ : ℤ, M.nodes k = (ℓ : ℝ) * atomSpacing N

/-- Definitional characterization of `QCMesh.isNodeAtomAligned`. -/
theorem QCMesh.isNodeAtomAligned_def {N : ℕ} (M : QCMesh N) (k : Fin (M.K + 1)) :
    M.isNodeAtomAligned k ↔ ∃ ℓ : ℤ, M.nodes k = (ℓ : ℝ) * atomSpacing N := by rfl

/-- Characterization `M.isNodeAtomAligned k ↔ nodeAtomFrac M k = 0`. -/
theorem isNodeAtomAligned_iff_nodeAtomFrac_eq_zero {N : ℕ} (M : QCMesh N) (k : Fin (M.K + 1)) :
    M.isNodeAtomAligned k ↔ nodeAtomFrac M k = 0 := by
  have hε := atomSpacing_pos M.hN; constructor
  · rintro ⟨ℓ, hℓ⟩
    have hidx : nodeAtomIndex M k = ℓ := by
      rw [nodeAtomIndex_def, hℓ, mul_div_cancel_right₀ _ hε.ne', Int.floor_intCast]
    rw [nodeAtomFrac_def, hidx, hℓ, sub_self, zero_div]
  · intro hf
    exact ⟨nodeAtomIndex M k, by rw [nodes_eq_nodeAtomIndex_add_nodeAtomFrac, hf, add_zero]⟩

/-- Set `K_U` of periodic QC node indices `k : Fin M.K` whose node `M.nodes k.succ` does not lie
on the atomistic lattice `ε ℤ` (`APosteriori.tex`, line 1062). -/
def nonAlignedQCNodes {N : ℕ} (M : QCMesh N) : Finset (Fin M.K) :=
  @Finset.filter (Fin M.K) (fun k : Fin M.K ↦ ¬ M.isNodeAtomAligned k.succ)
    (Classical.decPred _) Finset.univ

/-- Membership characterization for `nonAlignedQCNodes`. -/
@[simp] theorem mem_nonAlignedQCNodes_iff {N : ℕ} {M : QCMesh N} {k : Fin M.K} :
    k ∈ nonAlignedQCNodes M ↔ ¬ M.isNodeAtomAligned k.succ := by simp [nonAlignedQCNodes]

private lemma nodes_separation_nonAligned {N : ℕ} (M : QCMesh N) (halign : M.AtomInteriorAligned)
    {k₁ k₂ : Fin M.K} (hk₁ : k₁ ∈ nonAlignedQCNodes M) (hk₂ : k₂ ∈ nonAlignedQCNodes M)
    (hlt : k₁ < k₂) :
    atomSpacing N ≤ M.nodes k₂.succ - M.nodes k₁.succ ∧
      M.nodes k₂.succ - M.nodes k₁.succ ≤ 1 - 2 * atomSpacing N := by
  rw [mem_nonAlignedQCNodes_iff] at hk₁ hk₂; refine ⟨?_, ?_⟩
  · by_contra hlt_eps; push Not at hlt_eps
    let e : Fin M.K := ⟨k₁.val + 1, Nat.lt_of_le_of_lt hlt k₂.isLt⟩
    have he_lt : M.nodes e.succ - M.nodes e.castSucc < atomSpacing N := by
      have hle2 : M.nodes e.succ ≤ M.nodes k₂.succ :=
        M.strictMono.monotone (Fin.le_iff_val_le_val.mpr (by simpa [e] using hlt))
      linarith [show M.nodes k₁.succ = M.nodes e.castSucc from congrArg M.nodes rfl]
    by_cases hcont : ∀ i : Fin M.M, ¬ ((M.La i).val ≤ e.val ∧ e.val + 1 ≤ (M.Ra i).val)
    · linarith [M.continuum_elem_len e hcont, atomSpacing_pos M.hN]
    · push Not at hcont; rcases hcont with ⟨i, hi1, hi2⟩
      change (M.La i).val ≤ k₁.val + 1 at hi1; change k₁.val + 1 + 1 ≤ (M.Ra i).val at hi2
      rcases lt_or_eq_of_le hi1 with hlt_la | heq_la
      · exact hk₁ ((QCMesh.atomInteriorAligned_def M).mp halign i k₁.succ hlt_la
          (by simp only [Fin.val_succ]; omega))
      · rcases Nat.lt_or_ge k₂.succ.val (M.Ra i).val with hk2_lt | hle_ra
        · exact hk₂ ((QCMesh.atomInteriorAligned_def M).mp halign i k₂.succ
            (by rw [heq_la]; simp only [Fin.val_succ]; omega) hk2_lt)
        · have hla_eq : M.nodes (M.La i) = M.nodes k₁.succ :=
            congrArg M.nodes (by ext; simp [heq_la])
          have hra_le := M.strictMono.monotone (Fin.le_iff_val_le_val.mpr hle_ra)
          linarith [M.atom_subinterval_width i, atomSpacing_pos M.hN]
  · have hcont0 : ∀ i : Fin M.M, ¬ ((M.La i).val ≤ 0 ∧ 0 + 1 ≤ (M.Ra i).val) :=
      fun i ⟨h1, _⟩ ↦ absurd h1 (Nat.not_le.mpr (M.La_pos i))
    have h01 := M.continuum_elem_len ⟨0, M.hK⟩ hcont0
    have h01' : 2 * atomSpacing N ≤ M.nodes ⟨1, by omega⟩ - M.nodes 0 := by
      simpa using h01
    have h1 := M.strictMono.monotone
      (Fin.le_iff_val_le_val.mpr (by simp : (⟨1, by omega⟩ : Fin (M.K + 1)).val ≤ k₁.succ.val))
    have h2 := M.strictMono.monotone (Fin.le_last k₂.succ)
    rw [M.period_eq] at h2; linarith

/-- Modular injectivity: distinct non-aligned QC nodes have distinct atom cell indices modulo `N`
(under `M.AtomInteriorAligned`). -/
theorem injOn_nodeAtomIndex_mod_nonAlignedQCNodes {N : ℕ} (M : QCMesh N)
    (halign : M.AtomInteriorAligned) :
    Set.InjOn (fun k : Fin M.K ↦ nodeAtomIndex M k.succ % (N : ℤ)) (nonAlignedQCNodes M) := by
  intro k₁ hk₁ k₂ hk₂ heq; dsimp only at heq
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
    · rfl
    · exact (this hk₂ hk₁ heq.symm hgt).symm
  obtain ⟨hsep_lo, hsep_hi⟩ := nodes_separation_nonAligned M halign hk₁ hk₂ hlt
  have hε := atomSpacing_pos M.hN
  have hf₁ := nodeAtomFrac_mem_Ico M k₁.succ; have hf₂ := nodeAtomFrac_mem_Ico M k₂.succ
  have hdvd : (N : ℤ) ∣ nodeAtomIndex M k₂.succ - nodeAtomIndex M k₁.succ :=
    Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, heq, sub_self, Int.zero_emod])
  obtain ⟨m, hm⟩ := hdvd
  have hdiff : M.nodes k₂.succ - M.nodes k₁.succ =
      ((m : ℝ) * (N : ℝ) + (nodeAtomFrac M k₂.succ - nodeAtomFrac M k₁.succ)) * atomSpacing N := by
    rw [nodes_eq_nodeAtomIndex_add_nodeAtomFrac M k₁.succ,
      nodes_eq_nodeAtomIndex_add_nodeAtomFrac M k₂.succ]
    have hidx : (nodeAtomIndex M k₂.succ : ℝ) - (nodeAtomIndex M k₁.succ : ℝ) =
        (N : ℝ) * (m : ℝ) := by exact_mod_cast hm
    rw [← sub_mul]; congr 1; linarith [hidx]
  have hm_pos : 0 < m := by
    by_contra hm_le
    have h1 : (m : ℝ) * (N : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast not_lt.mp hm_le) (Nat.cast_nonneg N)
    have hlt_eps : M.nodes k₂.succ - M.nodes k₁.succ < atomSpacing N := by
      rw [hdiff]; nlinarith [hf₁.1, hf₂.2]
    linarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  have hbig : 1 - atomSpacing N < M.nodes k₂.succ - M.nodes k₁.succ := by
    rw [hdiff, add_mul, mul_assoc, mul_atomSpacing_cancel M.hN, mul_one]
    nlinarith [hf₂.1, hf₁.2, show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast M.hN]
  linarith

/-- Injectivity of `k ↦ nodeAtomIndex M k.succ` (`ℓ_k`) on `nonAlignedQCNodes M` (`K_U`). -/
theorem injOn_nodeAtomIndex_nonAlignedQCNodes {N : ℕ} (M : QCMesh N)
    (halign : M.AtomInteriorAligned) :
    Set.InjOn (fun k : Fin M.K ↦ nodeAtomIndex M k.succ) (nonAlignedQCNodes M) :=
  fun k₁ hk₁ k₂ hk₂ heq ↦ injOn_nodeAtomIndex_mod_nonAlignedQCNodes M halign hk₁ hk₂ (by simp [heq])

private lemma shifted_atom_not_in_Ioo_cell {N : ℕ} (hN : 0 < N) (ℓ : Fin N) (ℓ₀ m : ℤ) :
    (ℓ₀ : ℝ) * atomSpacing N + (m : ℝ) ∉
      Ioo ((ℓ.val : ℝ) * atomSpacing N) (((ℓ.val + 1 : ℕ) : ℝ) * atomSpacing N) := by
  intro ⟨h1, h2⟩; have hε := atomSpacing_pos hN
  have heq : (ℓ₀ : ℝ) * atomSpacing N + (m : ℝ) = ((ℓ₀ + m * (N : ℤ) : ℤ) : ℝ) * atomSpacing N := by
    push_cast; rw [add_mul, mul_assoc, mul_atomSpacing_cancel hN, mul_one]
  rw [heq] at h1 h2
  have hk1 : (ℓ.val : ℤ) < ℓ₀ + m * (N : ℤ) := by exact_mod_cast (mul_lt_mul_iff_left₀ hε).mp h1
  have hk2 : ℓ₀ + m * (N : ℤ) < (ℓ.val : ℤ) + 1 := by exact_mod_cast (mul_lt_mul_iff_left₀ hε).mp h2
  omega

private lemma qcNode_in_atomCell_info {N : ℕ} (M : QCMesh N) (ℓ : Fin N) (k : Fin M.K) (s : ℤ)
    (hk_in : M.nodes k.succ + (s : ℝ) ∈
      Ioo ((ℓ.val : ℝ) * atomSpacing N) (((ℓ.val + 1 : ℕ) : ℝ) * atomSpacing N)) :
    k ∈ nonAlignedQCNodes M ∧ nodeAtomIndex M k.succ % (N : ℤ) = (ℓ.val : ℤ) := by
  have hε := atomSpacing_pos M.hN
  by_cases hna : M.isNodeAtomAligned k.succ
  · rcases hna with ⟨ℓ₀, hℓ₀⟩; exact absurd (hℓ₀ ▸ hk_in) (shifted_atom_not_in_Ioo_cell M.hN ℓ ℓ₀ s)
  · have hsN : (s : ℝ) = ((s * (N : ℤ) : ℤ) : ℝ) * atomSpacing N := by
      push_cast; rw [mul_assoc, mul_atomSpacing_cancel M.hN, mul_one]
    have hfl : ⌊(M.nodes k.succ + (s : ℝ)) / atomSpacing N⌋ = (ℓ.val : ℤ) :=
      Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hε).mpr hk_in.1.le, by
        simpa [Nat.cast_add, Nat.cast_one, Int.cast_natCast, Int.cast_add, Int.cast_one] using
          (div_lt_iff₀ hε).mpr hk_in.2⟩
    have hfl' : ⌊(M.nodes k.succ + (s : ℝ)) / atomSpacing N⌋ =
        nodeAtomIndex M k.succ + s * (N : ℤ) := by
      rw [show (M.nodes k.succ + (s : ℝ)) / atomSpacing N =
          M.nodes k.succ / atomSpacing N + (s * (N : ℤ) : ℤ) by
        rw [hsN, add_div, mul_div_cancel_right₀ _ hε.ne'], Int.floor_add_intCast, nodeAtomIndex_def]
    refine ⟨mem_nonAlignedQCNodes_iff.mpr hna, ?_⟩
    rw [show nodeAtomIndex M k.succ = (ℓ.val : ℤ) - s * (N : ℤ) by linarith,
      Int.sub_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by exact_mod_cast ℓ.isLt)]

private lemma shifted_refinedNode_in_atomCell {N : ℕ} (M : QCMesh N) (ℓ : Fin N)
    (p : Fin (refinedCount M + 1)) (m : ℤ)
    (hmem : refinedNodes M p + (m : ℝ) ∈
      Ioo ((ℓ.val : ℝ) * atomSpacing N) (((ℓ.val + 1 : ℕ) : ℝ) * atomSpacing N)) :
    ∃ (k : Fin M.K) (s : ℤ), k ∈ nonAlignedQCNodes M ∧
      nodeAtomIndex M k.succ % (N : ℤ) = (ℓ.val : ℤ) ∧
      refinedNodes M p + (m : ℝ) = M.nodes k.succ + (s : ℝ) := by
  have hp_rng := (mem_range_refinedNodes_iff M (refinedNodes M p)).mp ⟨p, rfl⟩
  rcases hp_rng with ⟨j, hj⟩ | ⟨ℓ₀, hℓ₀, _⟩
  · by_cases hj0 : j = 0
    · subst hj0
      have hK : M.nodes 0 + (m : ℝ) = M.nodes (Fin.last M.K) + ((m - 1 : ℤ) : ℝ) := by
        rw [M.period_eq]; push_cast; ring
      let kLast : Fin M.K := ⟨M.K - 1, Nat.sub_lt M.hK Nat.one_pos⟩
      have hkl : kLast.succ = Fin.last M.K := by ext; simp [kLast]; have := M.hK; omega
      obtain ⟨hk, hmod⟩ := qcNode_in_atomCell_info M ℓ kLast (m - 1) (by rwa [hkl, ← hK, hj])
      exact ⟨kLast, m - 1, hk, hmod, by rw [← hj, hK, hkl]⟩
    · let j' : Fin M.K := ⟨j.val - 1, by omega⟩
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h ↦ hj0 (Fin.ext h))
      have hjs : j'.succ = j := by ext; simp [j']; omega
      rw [← hjs] at hj
      obtain ⟨hk, hmod⟩ := qcNode_in_atomCell_info M ℓ j' m (hj ▸ hmem)
      exact ⟨j', m, hk, hmod, by rw [hj]⟩
  · exact absurd (hℓ₀ ▸ hmem) (shifted_atom_not_in_Ioo_cell M.hN ℓ ℓ₀ m)

private lemma atom_mem_shifted_refinedNodes {N : ℕ} (M : QCMesh N) (j : ℤ) :
    ∃ p : Fin (refinedCount M + 1), ∃ m : ℤ,
      refinedNodes M p + (m : ℝ) = (j : ℝ) * atomSpacing N := by
  let x : ℝ := (j : ℝ) * atomSpacing N; let m : ℤ := ⌊x - M.nodes 0⌋
  have hmIcc : x - (m : ℝ) ∈ Icc (M.nodes 0) (M.nodes 0 + 1) :=
    ⟨by linarith [Int.floor_le (x - M.nodes 0)], by linarith [Int.lt_floor_add_one (x - M.nodes 0)]⟩
  have hx_eq : x - (m : ℝ) = ((j - m * (N : ℤ) : ℤ) : ℝ) * atomSpacing N := by
    dsimp only [x]; push_cast; rw [sub_mul, mul_assoc, mul_atomSpacing_cancel M.hN, mul_one]
  obtain ⟨p, hp⟩ := atom_mem_range_refinedNodes M (j - m * (N : ℤ)) (hx_eq ▸ hmIcc)
  exact ⟨p, m, by rw [hp, ← hx_eq]; ring⟩

private lemma exists_refinedNode_eq_sub_floor {N : ℕ} (M : QCMesh N) {x : ℝ}
    (hx : ∃ p : Fin (refinedCount M + 1), ∃ q : ℤ, refinedNodes M p + (q : ℝ) = x) :
    ∃ p' : Fin (refinedCount M + 1),
      p' < Fin.last (refinedCount M) ∧ refinedNodes M p' = x - (⌊x - M.nodes 0⌋ : ℝ) := by
  obtain ⟨p, q, hq⟩ := hx; let m : ℤ := ⌊x - M.nodes 0⌋
  have hm : x - (m : ℝ) ∈ Ico (M.nodes 0) (M.nodes 0 + 1) :=
    ⟨by linarith [Int.floor_le (x - M.nodes 0)], by linarith [Int.lt_floor_add_one (x - M.nodes 0)]⟩
  have hsub := (isStrictIntervalSubdivision_refinedNodes M).isIntervalSubdivision.mem_Icc p
  have hdiff_lo : (-2 : ℤ) < q - m := by
    exact_mod_cast (by push_cast; linarith [hm.1, hsub.2] : ((-2 : ℤ) : ℝ) < (q : ℝ) - (m : ℝ))
  have hdiff_hi : q - m < 1 := by
    exact_mod_cast (by push_cast; linarith [hm.2, hsub.1] : (q : ℝ) - (m : ℝ) < (1 : ℤ))
  rcases (by omega : q - m = 0 ∨ q - m = -1) with h0 | h1
  · have heq : refinedNodes M p = x - (m : ℝ) := by
      have : (q : ℝ) = (m : ℝ) := by exact_mod_cast sub_eq_zero.mp h0
      linarith
    have hlt : refinedNodes M p < refinedNodes M (Fin.last (refinedCount M)) := by
      rw [refinedNodes_last, heq]; exact hm.2
    exact ⟨p, (strictMono_refinedNodes M).lt_iff_lt.mp hlt, heq⟩
  · have hq1 : (q : ℝ) - (m : ℝ) = -1 := by exact_mod_cast h1
    refine ⟨0, ?_, by rw [refinedNodes_zero]; linarith [hm.1, hsub.2]⟩
    rw [Fin.lt_def, Fin.val_zero, Fin.val_last]; exact refinedCount_pos M

private lemma refinedInterp_eq_endpointAffine_of_no_interior {N : ℕ} (M : QCMesh N)
    {g : ℝ → ℝ} (hg : Function.Periodic g 1) {a b : ℝ} (hab : a < b)
    (ha : ∃ p : Fin (refinedCount M + 1), ∃ m : ℤ, refinedNodes M p + (m : ℝ) = a)
    (hb : ∃ p : Fin (refinedCount M + 1), ∃ m : ℤ, refinedNodes M p + (m : ℝ) = b)
    (hno : ∀ p : Fin (refinedCount M + 1), ∀ m : ℤ, refinedNodes M p + (m : ℝ) ∉ Ioo a b) :
    ∀ x ∈ Icc a b, refinedInterp M g x = endpointAffineInterp a b g x := by
  obtain ⟨p₁, hp₁_lt, hp₁_eq⟩ := exists_refinedNode_eq_sub_floor M ha
  let m : ℤ := ⌊a - M.nodes 0⌋; let e : Fin (refinedCount M) := ⟨p₁.val, hp₁_lt⟩
  have ha_eq : refinedNodes M e.castSucc + (m : ℝ) = a := by
    have : e.castSucc = p₁ := Fin.ext rfl; rw [this, hp₁_eq]; ring
  have hba : b - a ≤ 1 := by
    by_contra hgt; exact hno e.castSucc (m + 1) ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hb_eq : refinedNodes M e.succ + (m : ℝ) = b := by
    refine le_antisymm ?_ (le_of_not_gt fun hgt ↦
      hno e.succ m ⟨by linarith [strictMono_refinedNodes M e.castSucc_lt_succ], hgt⟩)
    by_contra hlt
    have hlo :=
      (isStrictIntervalSubdivision_refinedNodes M).isIntervalSubdivision.mem_Icc e.castSucc
    have hhi := (isStrictIntervalSubdivision_refinedNodes M).isIntervalSubdivision.mem_Icc e.succ
    have hm_b : ⌊b - M.nodes 0⌋ = m :=
      Int.floor_eq_iff.mpr ⟨by linarith [hlo.1], by linarith [hhi.2]⟩
    obtain ⟨p₂, _, hp₂_eq⟩ := exists_refinedNode_eq_sub_floor M hb
    change refinedNodes M p₂ = b - (⌊b - M.nodes 0⌋ : ℝ) at hp₂_eq; rw [hm_b] at hp₂_eq
    have hlt1 : refinedNodes M e.castSucc < refinedNodes M p₂ := by linarith
    have hlt2 : refinedNodes M p₂ < refinedNodes M e.succ := by linarith
    have h1 := (strictMono_refinedNodes M).lt_iff_lt.mp hlt1
    have h2 := (strictMono_refinedNodes M).lt_iff_lt.mp hlt2
    rw [Fin.lt_def, Fin.val_castSucc] at h1; rw [Fin.lt_def, Fin.val_succ] at h2; omega
  intro x hx; rw [← ha_eq, ← hb_eq] at hx ⊢
  exact refinedInterp_eq_endpointAffine_on_cell M hg e m hx

private lemma atomStrain_mod_eq {N : ℕ} (hN : 0 < N) {g : ℝ → ℝ} (hg : Function.Periodic g 1)
    (m : ℤ) :
    atomStrain N (atomVec N g) (m % (N : ℤ) + 1) = atomStrain N (atomVec N g) (m + 1) := by
  obtain ⟨q, hq⟩ : ∃ q : ℤ, m = m % (N : ℤ) + q * (N : ℤ) :=
    ⟨m / (N : ℤ), by linarith [Int.mul_ediv_add_emod m (N : ℤ)]⟩
  have hper : ∀ j : ℤ, atomVec N g (j + q * (N : ℤ)) = atomVec N g j := fun j ↦ by
    simp only [atomVec_apply]; push_cast
    rw [add_mul, mul_assoc, mul_atomSpacing_cancel hN, mul_one]
    simpa [mul_one] using hg.int_mul q ((j : ℝ) * atomSpacing N)
  have ha1 : m + 1 = (m % (N : ℤ) + 1) + q * (N : ℤ) := by linarith
  have ha2 : m + 1 - 1 = (m % (N : ℤ) + 1 - 1) + q * (N : ℤ) := by linarith
  rw [atomStrain_apply, atomStrain_apply]; congr 1; congr 1
  · rw [ha1, hper]
  · rw [ha2, hper]

private lemma atomCell_pairing_diff {N : ℕ} (M : QCMesh N) (halign : M.AtomInteriorAligned)
    {f v : ℝ → ℝ} (hf_per : Function.Periodic f 1) (hf_p1 : atomInterp N f = f)
    (hv_per : Function.Periodic v 1) (hv_p1 : atomInterp N v = v) (ℓ : Fin N) :
    ((∫ x in ((ℓ.val : ℝ) * atomSpacing N)..(((ℓ.val + 1 : ℕ) : ℝ) * atomSpacing N),
        refinedInterp M (fun x ↦ f x * v x) x) -
      (∫ x in ((ℓ.val : ℝ) * atomSpacing N)..(((ℓ.val + 1 : ℕ) : ℝ) * atomSpacing N),
        atomInterp N (fun x ↦ f x * v x) x)) =
      if h : ∃ k ∈ nonAlignedQCNodes M, nodeAtomIndex M k.succ % (N : ℤ) = (ℓ.val : ℤ)
      then -(1 / 2) * (atomSpacing N) ^ 3 * nodeAtomFrac M h.choose.succ *
        (1 - nodeAtomFrac M h.choose.succ) *
        atomStrain N (atomVec N f) (nodeAtomIndex M h.choose.succ + 1) *
        atomStrain N (atomVec N v) (nodeAtomIndex M h.choose.succ + 1)
      else 0 := by
  have hN := M.hN; have hε := atomSpacing_pos hN
  let g : ℝ → ℝ := fun x ↦ f x * v x
  have hg_per : Function.Periodic g 1 := fun x ↦ by simp [g, hf_per x, hv_per x]
  let ya : ℝ := (ℓ.val : ℝ) * atomSpacing N
  let yb : ℝ := ((ℓ.val + 1 : ℕ) : ℝ) * atomSpacing N
  have hlt_y : ya < yb := by
    dsimp only [ya, yb]; rw [Nat.cast_add, Nat.cast_one]
    exact mul_lt_mul_of_pos_right (by linarith) hε
  have ha_node := atom_mem_shifted_refinedNodes M (ℓ.val : ℤ)
  have hb_node : ∃ p : Fin (refinedCount M + 1), ∃ m : ℤ, refinedNodes M p + (m : ℝ) = yb := by
    simpa [yb] using atom_mem_shifted_refinedNodes M ((ℓ.val + 1 : ℕ) : ℤ)
  have hatom_cell : ∀ g' x, x ∈ Icc ya yb →
      atomInterp N g' x = endpointAffineInterp ya yb g' x := fun g' x hx ↦ by
    simpa [ya, yb, Nat.cast_add, Nat.cast_one] using atomInterp_eq_on_Icc hN g' ℓ.val
      (by simpa [ya, yb, Nat.cast_add, Nat.cast_one] using hx)
  have hint_a : (∫ x in ya..yb, atomInterp N g x) = (yb - ya) * (g ya + g yb) / 2 := by
    rw [← integral_endpointAffineInterp hlt_y.le g]
    exact intervalIntegral.integral_congr fun x hx ↦ hatom_cell g x (uIcc_of_le hlt_y.le ▸ hx)
  split_ifs with hex
  · set k := hex.choose; have hk_mem := hex.choose_spec.1; have hk_mod := hex.choose_spec.2
    obtain ⟨m, hm⟩ : ∃ m : ℤ, nodeAtomIndex M k.succ = (ℓ.val : ℤ) + m * (N : ℤ) :=
      ⟨nodeAtomIndex M k.succ / (N : ℤ), by
        linarith [Int.mul_ediv_add_emod (nodeAtomIndex M k.succ) (N : ℤ), hk_mod]⟩
    let z : ℝ := M.nodes k.succ - (m : ℝ)
    have hz_eq : z = ya + nodeAtomFrac M k.succ * atomSpacing N := by
      dsimp only [z, ya]; rw [nodes_eq_nodeAtomIndex_add_nodeAtomFrac, hm]
      push_cast; rw [add_mul, add_mul, mul_assoc, mul_atomSpacing_cancel hN, mul_one]; ring
    have hf_frac := nodeAtomFrac_mem_Ico M k.succ
    have hf_pos : 0 < nodeAtomFrac M k.succ := lt_of_le_of_ne hf_frac.1 fun heq ↦
      (mem_nonAlignedQCNodes_iff.mp hk_mem)
        ((isNodeAtomAligned_iff_nodeAtomFrac_eq_zero M k.succ).mpr heq.symm)
    have haz : ya < z := by rw [hz_eq]; exact lt_add_of_pos_right _ (mul_pos hf_pos hε)
    have hzb : z < yb := by
      rw [hz_eq]; dsimp only [ya, yb]; rw [Nat.cast_add, Nat.cast_one]; nlinarith [hf_frac.2]
    have hz_node : ∃ p : Fin (refinedCount M + 1), ∃ q : ℤ, refinedNodes M p + (q : ℝ) = z :=
      let ⟨p, hp⟩ := qcNode_mem_range_refinedNodes M k.succ
      ⟨p, -m, by rw [hp]; push_cast; simp [z, sub_eq_add_neg]⟩
    have hno_inner : ∀ (u v' : ℝ), ya ≤ u → v' ≤ yb → z ∉ Ioo u v' →
        ∀ p : Fin (refinedCount M + 1), ∀ q : ℤ, refinedNodes M p + (q : ℝ) ∉ Ioo u v' := by
      intro u v' hu hv' huv p q hmem
      have hmem_ab : refinedNodes M p + (q : ℝ) ∈ Ioo ya yb :=
        ⟨lt_of_le_of_lt hu hmem.1, lt_of_lt_of_le hmem.2 hv'⟩
      obtain ⟨k', s, hk'_mem, hk'_mod, hk'_eq⟩ := shifted_refinedNode_in_atomCell M ℓ p q hmem_ab
      have hk'_id : k' = k := injOn_nodeAtomIndex_mod_nonAlignedQCNodes M halign
        hk'_mem hk_mem (hk'_mod.trans hk_mod.symm)
      subst hk'_id; have hk'_ab : M.nodes k.succ + (s : ℝ) ∈ Ioo ya yb := hk'_eq ▸ hmem_ab
      have hsN : (s : ℝ) = ((s * (N : ℤ) : ℤ) : ℝ) * atomSpacing N := by
        push_cast; rw [mul_assoc, mul_atomSpacing_cancel hN, mul_one]
      have hfl : ⌊(M.nodes k.succ + (s : ℝ)) / atomSpacing N⌋ = (ℓ.val : ℤ) :=
        Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hε).mpr hk'_ab.1.le, by
          simpa [yb, Nat.cast_add, Nat.cast_one, Int.cast_natCast, Int.cast_add, Int.cast_one]
            using (div_lt_iff₀ hε).mpr hk'_ab.2⟩
      have hfl' : ⌊(M.nodes k.succ + (s : ℝ)) / atomSpacing N⌋ =
          nodeAtomIndex M k.succ + s * (N : ℤ) := by
        rw [show (M.nodes k.succ + (s : ℝ)) / atomSpacing N =
            M.nodes k.succ / atomSpacing N + (s * (N : ℤ) : ℤ) by
            rw [hsN, add_div, mul_div_cancel_right₀ _ hε.ne'],
          Int.floor_add_intCast, nodeAtomIndex_def]
      have hs_eq : s = -m := mul_right_cancel₀ (Int.natCast_ne_zero.mpr hN.ne') (by linarith)
      exact huv ((by rw [hk'_eq, hs_eq]; push_cast; simp [z, sub_eq_add_neg] :
        refinedNodes M p + (q : ℝ) = z) ▸ hmem)
    have hcr := continuous_refinedInterp M hg_per
    have hcr1 : IntervalIntegrable (refinedInterp M g) volume ya z := hcr.intervalIntegrable ya z
    have hcr2 : IntervalIntegrable (refinedInterp M g) volume z yb := hcr.intervalIntegrable z yb
    have hint_r1 : (∫ x in ya..z, refinedInterp M g x) = (z - ya) * (g ya + g z) / 2 := by
      rw [← integral_endpointAffineInterp haz.le g]
      exact intervalIntegral.integral_congr fun x hx ↦
        refinedInterp_eq_endpointAffine_of_no_interior M hg_per haz ha_node hz_node
          (hno_inner ya z le_rfl hzb.le (fun h ↦ h.2.false)) x (uIcc_of_le haz.le ▸ hx)
    have hint_r2 : (∫ x in z..yb, refinedInterp M g x) = (yb - z) * (g z + g yb) / 2 := by
      rw [← integral_endpointAffineInterp hzb.le g]
      exact intervalIntegral.integral_congr fun x hx ↦
        refinedInterp_eq_endpointAffine_of_no_interior M hg_per hzb hz_node hb_node
          (hno_inner z yb haz.le le_rfl (fun h ↦ h.1.false)) x (uIcc_of_le hzb.le ▸ hx)
    have hlen : yb - ya = atomSpacing N := by
      dsimp only [ya, yb]; rw [Nat.cast_add, Nat.cast_one]; ring
    have eval_z : ∀ {q : ℝ → ℝ}, atomInterp N q = q →
        q z = (1 - nodeAtomFrac M k.succ) * q ya + nodeAtomFrac M k.succ * q yb := fun hq ↦ by
      conv_lhs => rw [← hq, hatom_cell _ z ⟨haz.le, hzb.le⟩]
      rw [endpointAffineInterp_apply, hz_eq, hlen, add_sub_cancel_left,
        mul_div_cancel_right₀ _ hε.ne']; ring
    have strain_eq : ∀ {q : ℝ → ℝ}, Function.Periodic q 1 →
        atomStrain N (atomVec N q) (nodeAtomIndex M k.succ + 1) = (q yb - q ya) / atomSpacing N :=
      fun {q} hq ↦ by
        have h1 : ((ℓ.val + m * (N : ℤ) + 1 : ℤ) : ℝ) * atomSpacing N = yb + (m : ℝ) := by
          dsimp only [yb]; push_cast
          rw [add_mul, add_mul, mul_assoc, mul_atomSpacing_cancel hN, mul_one]; ring
        have h0 : ((ℓ.val + m * (N : ℤ) : ℤ) : ℝ) * atomSpacing N = ya + (m : ℝ) := by
          dsimp only [ya]; push_cast; rw [add_mul, mul_assoc, mul_atomSpacing_cancel hN, mul_one]
        rw [atomStrain_apply, atomVec_apply, atomVec_apply, add_sub_cancel_right, hm, h1, h0]
        simpa [mul_one] using congrArg₂ (fun a b ↦ (a - b) / atomSpacing N)
          (hq.int_mul m yb) (hq.int_mul m ya)
    rw [← intervalIntegral.integral_add_adjacent_intervals hcr1 hcr2, hint_r1, hint_r2, hint_a]
    simp only [g, strain_eq hf_per, strain_eq hv_per, eval_z hf_p1, eval_z hv_p1]
    rw [hz_eq, show yb = ya + atomSpacing N by linarith]; field_simp [hε.ne']; ring
  · have hno : ∀ p : Fin (refinedCount M + 1), ∀ m : ℤ, refinedNodes M p + (m : ℝ) ∉ Ioo ya yb :=
      fun p m hmem ↦ let ⟨k, _, hk, hmod, _⟩ := shifted_refinedNode_in_atomCell M ℓ p m hmem
      hex ⟨k, hk, hmod⟩
    have hint_r : (∫ x in ya..yb, refinedInterp M g x) = (yb - ya) * (g ya + g yb) / 2 := by
      rw [← integral_endpointAffineInterp hlt_y.le g]
      exact intervalIntegral.integral_congr fun x hx ↦
        refinedInterp_eq_endpointAffine_of_no_interior M hg_per hlt_y ha_node hb_node hno x
          (uIcc_of_le hlt_y.le ▸ hx)
    rw [hint_r, hint_a, sub_self]

/-- **Lemma 2 (`APosteriori.tex`, line 1059)**:
For `1`-periodic `P₁(T^ε)` functions `f, v` on a standard QC mesh (`M.AtomInteriorAligned`),
`|⟨f, v⟩_r - ⟨f, v⟩_ε| ≤ (1 / 8) * ε^2 * ‖f'‖_{ℓ²_ε(K_U)} * ‖v'‖_{ℓ²_ε}`. -/
theorem abs_refinedPairing_sub_atomExtPairing_le {N : ℕ} (M : QCMesh N)
    (halign : M.AtomInteriorAligned) {f v : ℝ → ℝ}
    (hf_per : Function.Periodic f 1) (hf_p1 : atomInterp N f = f)
    (hv_per : Function.Periodic v 1) (hv_p1 : atomInterp N v = v) :
    |refinedPairing M f v - atomExtPairing N f v| ≤
      (1 / 8) * (atomSpacing N) ^ 2 *
        Real.sqrt (∑ k ∈ nonAlignedQCNodes M, atomSpacing N *
          (atomStrain N (atomVec N f) (nodeAtomIndex M k.succ + 1)) ^ 2) *
        atomL2Norm N (atomStrain N (atomVec N v)) := by
  have hN := M.hN; have hε := atomSpacing_pos hN
  let g : ℝ → ℝ := fun x ↦ f x * v x
  have hg_per : Function.Periodic g 1 := fun x ↦ by simp [g, hf_per x, hv_per x]
  let y : Fin (N - 1 + 2) → ℝ := fun j ↦ (j.val : ℝ) * atomSpacing N
  have hyl : y (Fin.last (N - 1 + 1)) = 1 := by
    simp [y, Fin.val_last, show N - 1 + 1 = N by omega, mul_atomSpacing_cancel hN]
  have hsplit : ∀ h : ℝ → ℝ, Continuous h → (∫ x in (0 : ℝ)..1, h x) =
      ∑ ℓ : Fin N, ∫ x in ((ℓ.val : ℝ) * atomSpacing N)..
        (((ℓ.val + 1 : ℕ) : ℝ) * atomSpacing N), h x := fun h hc ↦ by
    rw [← show y 0 = 0 by simp [y], ← hyl,
      integral_subdivision_eq_sum (fun ℓ ↦ hc.intervalIntegrable _ _)]
    refine Finset.sum_bij (fun (ℓ : Fin (N - 1 + 1)) _ ↦ ⟨ℓ.val, by omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ by ext; simpa using congrArg Fin.val heq)
      (fun ℓ _ ↦ ⟨⟨ℓ.val, by omega⟩, Finset.mem_univ _, by ext; rfl⟩)
      fun ℓ _ ↦ by simp [y, Nat.cast_add]
  rw [refinedPairing_def, atomExtPairing_def, hsplit _ (continuous_refinedInterp M hg_per),
    hsplit _ (continuous_atomInterp hN g), ← Finset.sum_sub_distrib]
  let term : Fin M.K → ℝ := fun k ↦
    -(1 / 2) * (atomSpacing N) ^ 3 * nodeAtomFrac M k.succ * (1 - nodeAtomFrac M k.succ) *
      atomStrain N (atomVec N f) (nodeAtomIndex M k.succ + 1) *
      atomStrain N (atomVec N v) (nodeAtomIndex M k.succ + 1)
  have hdiff_cell : (∑ ℓ : Fin N,
      ((∫ x in ((ℓ.val : ℝ) * atomSpacing N)..(((ℓ.val + 1 : ℕ) : ℝ) * atomSpacing N),
          refinedInterp M g x) -
        (∫ x in ((ℓ.val : ℝ) * atomSpacing N)..(((ℓ.val + 1 : ℕ) : ℝ) * atomSpacing N),
          atomInterp N g x))) =
      ∑ ℓ : Fin N,
        if h : ∃ k ∈ nonAlignedQCNodes M, nodeAtomIndex M k.succ % (N : ℤ) = (ℓ.val : ℤ)
        then term h.choose else 0 :=
    Finset.sum_congr rfl fun ℓ _ ↦ atomCell_pairing_diff M halign hf_per hf_p1 hv_per hv_p1 ℓ
  let idxMod : Fin M.K → Fin N := fun k ↦ ⟨(nodeAtomIndex M k.succ % (N : ℤ)).toNat, by
    have := Int.emod_nonneg (nodeAtomIndex M k.succ) (Int.natCast_ne_zero.mpr hN.ne')
    have := Int.emod_lt_of_pos (nodeAtomIndex M k.succ) (Int.natCast_pos.mpr hN); omega⟩
  have hidxMod_eq : ∀ k, ((idxMod k).val : ℤ) = nodeAtomIndex M k.succ % (N : ℤ) :=
    fun k ↦ Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hN.ne'))
  have hidxMod_inj : Set.InjOn idxMod (nonAlignedQCNodes M) := fun k₁ hk₁ k₂ hk₂ heq ↦
    injOn_nodeAtomIndex_mod_nonAlignedQCNodes M halign hk₁ hk₂
      (by change nodeAtomIndex M k₁.succ % (N : ℤ) = nodeAtomIndex M k₂.succ % (N : ℤ)
          rw [← hidxMod_eq k₁, ← hidxMod_eq k₂, heq])
  have hsum_eq : (∑ ℓ : Fin N,
      if h : ∃ k ∈ nonAlignedQCNodes M, nodeAtomIndex M k.succ % (N : ℤ) = (ℓ.val : ℤ)
      then term h.choose else 0) = ∑ k ∈ nonAlignedQCNodes M, term k := by
    let p_ℓ : Fin N → Prop :=
      fun ℓ ↦ ∃ k ∈ nonAlignedQCNodes M, nodeAtomIndex M k.succ % (N : ℤ) = (ℓ.val : ℤ)
    have hsub : Finset.univ.filter p_ℓ ⊆ Finset.univ := Finset.filter_subset _ _
    rw [← Finset.sum_subset hsub
      (fun ℓ _ hℓ ↦ dite_eq_right (fun h ↦ hℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))]
    refine Finset.sum_bij (fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2.choose)
      (fun _ hℓ ↦ (Finset.mem_filter.mp hℓ).2.choose_spec.1)
      (fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq ↦ by
        ext; exact Int.ofNat.inj ((Finset.mem_filter.mp hℓ₁).2.choose_spec.2.symm.trans
          (by rw [heq]; exact (Finset.mem_filter.mp hℓ₂).2.choose_spec.2)))
      (fun k hk ↦ ⟨idxMod k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hk, (hidxMod_eq k).symm⟩,
        by
          have hexk : ∃ k' ∈ nonAlignedQCNodes M,
              nodeAtomIndex M k'.succ % (N : ℤ) = ((idxMod k).val : ℤ) :=
            ⟨k, hk, (hidxMod_eq k).symm⟩
          exact injOn_nodeAtomIndex_mod_nonAlignedQCNodes M halign hexk.choose_spec.1 hk
            (hexk.choose_spec.2.trans (hidxMod_eq k))⟩)
      fun ℓ hℓ ↦ dite_eq_left (Finset.mem_filter.mp hℓ).2
  change |∑ ℓ : Fin N, _| ≤ _; rw [hdiff_cell, hsum_eq]
  have htri : |∑ k ∈ nonAlignedQCNodes M, term k| ≤
      (1 / 8) * (atomSpacing N) ^ 2 * ∑ k ∈ nonAlignedQCNodes M, atomSpacing N *
        |atomStrain N (atomVec N f) (nodeAtomIndex M k.succ + 1)| *
        |atomStrain N (atomVec N v) (nodeAtomIndex M k.succ + 1)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hf_frac := nodeAtomFrac_mem_Ico M k.succ
    have hq4 : nodeAtomFrac M k.succ * (1 - nodeAtomFrac M k.succ) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (nodeAtomFrac M k.succ - 1 / 2)]
    dsimp only [term]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (pow_pos hε 3),
      abs_of_nonneg hf_frac.1, abs_of_nonneg (sub_nonneg.mpr hf_frac.2.le)]
    have hbound : (1 / 2) * (atomSpacing N) ^ 3 *
        (nodeAtomFrac M k.succ * (1 - nodeAtomFrac M k.succ)) ≤ (1 / 8) * (atomSpacing N) ^ 3 := by
      nlinarith [pow_pos hε 3]
    calc ((1 / 2) * (atomSpacing N) ^ 3 * nodeAtomFrac M k.succ * (1 - nodeAtomFrac M k.succ) *
          |atomStrain N (atomVec N f) (nodeAtomIndex M k.succ + 1)| *
          |atomStrain N (atomVec N v) (nodeAtomIndex M k.succ + 1)|)
        = ((1 / 2) * (atomSpacing N) ^ 3 * (nodeAtomFrac M k.succ * (1 - nodeAtomFrac M k.succ))) *
          (|atomStrain N (atomVec N f) (nodeAtomIndex M k.succ + 1)| *
            |atomStrain N (atomVec N v) (nodeAtomIndex M k.succ + 1)|) := by ring
      _ ≤ ((1 / 8) * (atomSpacing N) ^ 3) * _ :=
          mul_le_mul_of_nonneg_right hbound (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = _ := by ring
  have hcs := sum_weighted_abs_mul_le (nonAlignedQCNodes M) (fun _ _ ↦ hε.le)
    (fun k ↦ atomStrain N (atomVec N f) (nodeAtomIndex M k.succ + 1))
    (fun k ↦ atomStrain N (atomVec N v) (nodeAtomIndex M k.succ + 1))
  have hv_le : (∑ k ∈ nonAlignedQCNodes M,
      atomSpacing N * (atomStrain N (atomVec N v) (nodeAtomIndex M k.succ + 1)) ^ 2) ≤
      atomL2NormSq N (atomStrain N (atomVec N v)) := by
    rw [atomL2NormSq_def]
    have hmap : (∑ k ∈ nonAlignedQCNodes M,
        atomSpacing N * (atomStrain N (atomVec N v) (nodeAtomIndex M k.succ + 1)) ^ 2) =
        ∑ ℓ ∈ (nonAlignedQCNodes M).image (fun k ↦ ((idxMod k).val : ℤ) + 1),
          atomSpacing N * (atomStrain N (atomVec N v) ℓ) ^ 2 := by
      rw [Finset.sum_image (fun k₁ hk₁ k₂ hk₂ heq ↦
        hidxMod_inj hk₁ hk₂ (by ext; exact_mod_cast add_right_cancel heq))]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hidxMod_eq k, atomStrain_mod_eq hN hv_per]
    rw [hmap]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ ↦ ?_)
      (fun _ _ _ ↦ mul_nonneg hε.le (sq_nonneg _))
    rcases Finset.mem_image.mp hℓ with ⟨k, _, rfl⟩
    simp only [Finset.mem_Icc]; have := (idxMod k).isLt; omega
  have hsqrt : (∑ k ∈ nonAlignedQCNodes M, atomSpacing N *
        |atomStrain N (atomVec N f) (nodeAtomIndex M k.succ + 1)| *
        |atomStrain N (atomVec N v) (nodeAtomIndex M k.succ + 1)|) ≤
      Real.sqrt (∑ k ∈ nonAlignedQCNodes M,
          atomSpacing N * (atomStrain N (atomVec N f) (nodeAtomIndex M k.succ + 1)) ^ 2) *
        atomL2Norm N (atomStrain N (atomVec N v)) := by
    rw [atomL2Norm_def]
    exact hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv_le) (Real.sqrt_nonneg _))
  simpa only [mul_assoc] using htri.trans (mul_le_mul_of_nonneg_left hsqrt (by positivity))

/-- **Remark 1 (`APosteriori.tex`, line 1120)**: If `nonAlignedQCNodes M = ∅` (every periodic QC
node lies on the atomistic lattice `ε ℤ`), then `refinedPairing M f v = atomExtPairing N f v` for
all `1`-periodic `f, v` (without requiring `f, v ∈ P₁(T^ε)`). -/
theorem refinedPairing_eq_atomExtPairing_of_nonAlignedQCNodes_empty {N : ℕ} (M : QCMesh N)
    (hempty : nonAlignedQCNodes M = ∅) {f v : ℝ → ℝ}
    (hf_per : Function.Periodic f 1) (hv_per : Function.Periodic v 1) :
    refinedPairing M f v = atomExtPairing N f v := by
  have hN := M.hN; have hε := atomSpacing_pos hN
  have halign_all : ∀ k : Fin (M.K + 1), M.isNodeAtomAligned k := Fin.cases (by
    have hmem : (⟨M.K - 1, Nat.sub_lt M.hK Nat.one_pos⟩ : Fin M.K) ∉ nonAlignedQCNodes M := by
      rw [hempty]; exact Finset.notMem_empty _
    rw [mem_nonAlignedQCNodes_iff, not_not] at hmem
    obtain ⟨ℓ, hℓ⟩ := by
      simpa [Fin.succ_mk, show M.K - 1 + 1 = M.K by have := M.hK; omega] using hmem
    rw [show (⟨M.K, Nat.lt_succ_self _⟩ : Fin (M.K + 1)) = Fin.last M.K from rfl,
      M.period_eq] at hℓ
    exact ⟨ℓ - (N : ℤ), by push_cast; rw [sub_mul, mul_atomSpacing_cancel hN]; linarith⟩) fun j ↦ by
      have hmem : j ∉ nonAlignedQCNodes M := by rw [hempty]; exact Finset.notMem_empty _
      exact not_not.mp (mem_nonAlignedQCNodes_iff.not.mp hmem)
  have hnode_eq : ∀ p : Fin (refinedCount M + 1),
      ∃ ℓ : ℤ, refinedNodes M p = (ℓ : ℝ) * atomSpacing N := fun p ↦ by
    have hp_rng := (mem_range_refinedNodes_iff M (refinedNodes M p)).mp ⟨p, rfl⟩
    rcases hp_rng with ⟨j, hj⟩ | ⟨ℓ, hℓ, _⟩
    · obtain ⟨ℓ, hℓ⟩ := halign_all j; exact ⟨ℓ, hj.symm.trans hℓ⟩
    · exact ⟨ℓ, hℓ.symm⟩
  let g : ℝ → ℝ := fun x ↦ f x * v x
  have hg_per : Function.Periodic g 1 := fun x ↦ by simp [g, hf_per x, hv_per x]
  rw [refinedPairing_def, atomExtPairing_def]; refine intervalIntegral.integral_congr fun x _ ↦ ?_
  let m : ℤ := ⌊x - M.nodes 0⌋
  have hx_ico : x - (m : ℝ) ∈ Ico (M.nodes 0) (M.nodes 0 + 1) :=
    ⟨by linarith [Int.floor_le (x - M.nodes 0)], by linarith [Int.lt_floor_add_one (x - M.nodes 0)]⟩
  obtain ⟨e, he, -⟩ :=
    (isStrictIntervalSubdivision_refinedNodes M).isIntervalSubdivision.existsUnique_mem_Ico hx_ico
  obtain ⟨ℓ₀, hℓ₀⟩ := hnode_eq e.castSucc; obtain ⟨ℓ₁, hℓ₁⟩ := hnode_eq e.succ
  have hlt_e := strictMono_refinedNodes M e.castSucc_lt_succ
  have hstep_le := refinedStep_le_atomSpacing M e; rw [refinedStep_apply] at hstep_le
  have hℓ1_eq : ℓ₁ = ℓ₀ + 1 := by
    have h1 : ℓ₀ < ℓ₁ := by
      have h1r : (ℓ₀ : ℝ) * atomSpacing N < (ℓ₁ : ℝ) * atomSpacing N := by linarith
      exact_mod_cast (mul_lt_mul_iff_left₀ hε).mp h1r
    have h2 : ℓ₁ - ℓ₀ ≤ 1 := by
      have hmul : atomSpacing N * ((ℓ₁ : ℝ) - (ℓ₀ : ℝ)) ≤ atomSpacing N * 1 := by linarith
      exact_mod_cast (mul_le_mul_iff_right₀ hε).mp hmul
    omega
  have hper_a := (periodic_atomInterp N hg_per).int_mul m (x - (m : ℝ))
  simp only [mul_one, sub_add_cancel] at hper_a
  have hxm_a :
      x - (m : ℝ) ∈ Icc ((ℓ₀ : ℝ) * atomSpacing N) (((ℓ₀ + 1 : ℤ) : ℝ) * atomSpacing N) := by
    rw [← hℓ₀, ← hℓ1_eq, ← hℓ₁]; exact ⟨he.1, he.2.le⟩
  rw [refinedInterp_eq_endpointAffine_on_cell M hg_per e m ⟨by linarith [he.1], by linarith [he.2]⟩,
    hper_a, atomInterp_eq_on_Icc hN g ℓ₀ hxm_a]
  have h1p := hg_per.int_mul m ((ℓ₀ : ℝ) * atomSpacing N)
  have h2p := hg_per.int_mul m (((ℓ₀ + 1 : ℤ) : ℝ) * atomSpacing N)
  simp only [mul_one] at h1p h2p
  rw [endpointAffineInterp_apply, endpointAffineInterp_apply, hℓ₀, hℓ₁, hℓ1_eq, ← h1p, ← h2p]
  congr 1; ring_nf

/-- **Counterexample to `APosteriori.tex` line 1056 (Lemma 2)**: Lemma 2's
statement in the paper writes `f, v ∈ C⁰(ℝ)` without requiring `f, v ∈ P₁(T^ε)`. For `1`-periodic
smooth functions `f, v` vanishing at every atomistic node `ε ℤ` (so `f' = 0` and `v' = 0`, making
the RHS `0`) while nonzero at a non-aligned QC node, `|⟨f, v⟩_r - ⟨f, v⟩_ε| > 0`. -/
theorem lemmaResGraExEn1_continuous_counterexample :
    ∃ (N : ℕ) (M : QCMesh N) (f v : ℝ → ℝ),
      Continuous f ∧ Function.Periodic f 1 ∧
      Continuous v ∧ Function.Periodic v 1 ∧
      (1 / 8) * (atomSpacing N) ^ 2 *
        Real.sqrt (∑ k ∈ nonAlignedQCNodes M, atomSpacing N *
          (atomStrain N (atomVec N f) (nodeAtomIndex M k.succ + 1)) ^ 2) *
        atomL2Norm N (atomStrain N (atomVec N v)) <
      |refinedPairing M f v - atomExtPairing N f v| := by
  let nodes8 : Fin 4 → ℝ := ![0, 9 / 32, 18 / 32, 1]
  let M8 : QCMesh 8 :=
    { hN := by decide, K := 3, hK := by decide, nodes := nodes8,
      strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [nodes8],
      period_eq := by norm_num [nodes8], δ := 3 / 8,
      two_atomSpacing_lt_δ := by norm_num [atomSpacing_def],
      neg_one_lt_nodes_zero := by norm_num [nodes8],
      neg_δ_lt_nodes_zero := by norm_num [nodes8], nodes_zero_le_zero := by norm_num [nodes8],
      M := 0, La := Fin.elim0, Ra := Fin.elim0,
      La_lt_Ra := fun i ↦ Fin.elim0 i, Ra_lt_La := fun i ↦ Fin.elim0 i,
      δ_le_nodes_La := fun i ↦ Fin.elim0 i, nodes_Ra_le_one_sub_δ := fun i ↦ Fin.elim0 i,
      atom_subinterval_width := fun i ↦ Fin.elim0 i, atom_mem_nodes := fun i ↦ Fin.elim0 i,
      continuum_elem_len := fun k _ ↦ by fin_cases k <;> norm_num [nodes8, atomSpacing_def] }
  let f : ℝ → ℝ := fun x ↦ Real.sin (2 * Real.pi * 8 * x)
  have hf_per : Function.Periodic f 1 := fun x ↦ by
    simp only [f]
    rw [show 2 * Real.pi * 8 * (x + 1) = 2 * Real.pi * 8 * x + (8 : ℕ) * (2 * Real.pi) by ring]
    exact Real.sin_add_nat_mul_two_pi _ 8
  have hf_zero : ∀ ℓ : ℤ, f ((ℓ : ℝ) * atomSpacing 8) = 0 := fun ℓ ↦ by
    simp only [f, atomSpacing_def]
    rw [show 2 * Real.pi * 8 * ((ℓ : ℝ) * ((8 : ℕ) : ℝ)⁻¹) = 0 + (ℓ : ℝ) * (2 * Real.pi) by
      push_cast; ring, Real.sin_periodic.int_mul ℓ 0, Real.sin_zero]
  have hstrain_zero : ∀ ℓ : ℤ, atomStrain 8 (atomVec 8 f) ℓ = 0 := fun ℓ ↦ by
    rw [atomStrain_apply, atomVec_apply, atomVec_apply, hf_zero ℓ, hf_zero (ℓ - 1), sub_self,
      zero_div]
  have ha_zero : atomExtPairing 8 f f = 0 := by
    rw [atomExtPairing_eq_sum (by decide) hf_per hf_per]
    exact Finset.sum_eq_zero fun ℓ _ ↦ by simp [atomVec_apply, hf_zero]
  have hpair_pos : 0 < refinedPairing M8 f f := by
    rw [refinedPairing_eq_nodal_sum M8 hf_per hf_per]
    refine Finset.sum_pos' (fun j _ ↦ by
      rw [mul_assoc, ← sq]; exact mul_nonneg (refinedDualStep_pos M8 j).le (sq_nonneg _)) ?_
    obtain ⟨p, hp⟩ := qcNode_mem_range_refinedNodes M8 1
    have hp0 : p.val ≠ 0 := fun h ↦ by
      have hpz : p = 0 := Fin.ext h; rw [hpz, refinedNodes_zero] at hp; norm_num [M8, nodes8] at hp
    let j : Fin (refinedCount M8) := ⟨p.val - 1, by omega⟩
    refine ⟨j, Finset.mem_univ _, ?_⟩
    have hfval : f (refinedNodes M8 j.succ) = 1 := by
      have hjs : j.succ = p := by ext; simp [j]; omega
      have hn1 : M8.nodes 1 = (9 / 32 : ℝ) := by norm_num [M8, nodes8]
      rw [hjs, hp, hn1]; simp only [f]
      rw [show 2 * Real.pi * 8 * (9 / 32 : ℝ) = Real.pi / 2 + (2 : ℕ) * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    rw [hfval, mul_one, mul_one]; exact refinedDualStep_pos M8 j
  refine ⟨8, M8, f, f, by fun_prop, hf_per, by fun_prop, hf_per, ?_⟩
  simp only [atomL2Norm_def, atomL2NormSq_def, hstrain_zero, sq, mul_zero, Finset.sum_const_zero,
    Real.sqrt_zero, mul_zero, ha_zero, sub_zero, abs_of_pos hpair_pos, hpair_pos]

end Papers.arxiv_1112_5480

end
