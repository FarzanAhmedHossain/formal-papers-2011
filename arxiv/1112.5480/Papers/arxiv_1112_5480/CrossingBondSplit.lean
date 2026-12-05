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

public import Papers.arxiv_1112_5480.BondCrossing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Crossing-Bond Splitting Formulas (Appendix A)

Formalizes the unified crossing-bond energy and stored-residual splitting theorems
(`modAtomBond_energy_split`, `modAtomBond_atom_cont_split`), aligned interface lattice coordinates
(`laNode_atom_nodes`, `raNode_atom_nodes`), and Case 1/2/3 crossing-bond evaluations from Hao Wang,
*A Posteriori Error Estimates for Energy-Based Quasicontinuum Approximations of a Periodic Chain*
(`arXiv:1112.5480v1`, Section 3.2, Section 5.2, and Appendix A), under standard Lean axioms.

## Main declarations

* `modAtomBond_energy_split`, `modAtomBond_atom_cont_split`.
* `laNode_atom_nodes`, `raNode_atom_nodes`, `atomStrain_one`, `atomStrain_sum_two`,
  `linear_split_v`.
* `interiorContNode_crossing_split`.

## Formalization Notes

* Derivative residual formulas carry negated signs in `APosteriori.tex` lines 952–959 (`La_i`,
  `b₁`) and lines 989–1002 (`k ∈ K'_c`), print `\phi'(\theta_k y'_h|_{T_k})` at line 2096,
  duplicate `v'_{\ell_k}` and omit `2` inside `\phi'(2y'_h)` at lines 2225–2231 (`La_i`, `b₁`),
  and omit `2` inside `\phi'(2y'_h)` at line 2354 (`Ra_i`, `b₁`).
* Stored-energy jump formulas at lines 1732–1771, 2173–2175, 2237–2238, 2241–2266, 2328–2329,
  and 2361–2364 print `2\varepsilon` for `(1/2)\varepsilon` in `b₁, b₂`, `(1+\theta)\theta` for
  `1+\theta`, omit `2` before `\phi(...)`, swap `\theta` and `2-\theta` in Case 1 `b₂`
  (1768–1770, 2173–2175), omit the `b₂` energy jump in Appendix A Case 2 (2241–2266), and
  copy `b₀` into Appendix A Case 3 `b₂` (2328–2329).
-/

public section

noncomputable section

namespace Papers.arxiv_1112_5480

open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal NNReal Interval Topology

private lemma isOpen_atomRegion {N : ℕ} (M : QCMesh N) : IsOpen M.atomRegion := by
  rw [isOpen_iff_mem_nhds]; intro x hx
  let m : ℤ := ⌊x⌋
  have hm0 : x - (m : ℝ) ∈ Ico (0 : ℝ) (0 + 1) :=
    ⟨sub_nonneg.mpr (Int.floor_le x),
      by rw [zero_add]; exact sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)⟩
  have hper_a : Function.Periodic (· ∈ M.atomRegion) 1 :=
    fun z ↦ propext (M.mem_atomRegion_add_one z)
  have hs := hper_a.int_mul m (x - (m : ℝ))
  simp only [mul_one, sub_add_cancel, eq_iff_iff] at hs
  have hx0 := hs.mp hx
  rw [M.atomRegion_def, Set.mem_ofPred_eq, periodicWrap_eq_self zero_lt_one hm0,
    M.atomRegion01_def, mem_iUnion] at hx0
  obtain ⟨i, hi⟩ := hx0
  exact mem_of_superset (Ioo_mem_nhds (by linarith [hi.1]) (by linarith [hi.2])) fun z hz ↦
    atomSubinterval_shift_subset_atomRegion M i m le_rfl le_rfl ⟨hz.1, hz.2⟩

private lemma modAtomBond_shift_endpoints {N : ℕ} (M : QCMesh N) (idx : ℤ) (isNext : Bool) :
    let b := modAtomBond N M.hN idx isNext; let q : ℤ := idx / (N : ℤ)
    bondLeft b + (q : ℝ) = (idx : ℝ) * atomSpacing N ∧
    bondRight b + (q : ℝ) = ((idx + (b.range : ℤ) : ℤ) : ℝ) * atomSpacing N := by
  intro b q; have hN := M.hN
  have hmod_eq : idx = (idx % (N : ℤ)) + (N : ℤ) * q := (Int.emod_add_mul_ediv idx N).symm
  have hnat : ((idx % (N : ℤ)).toNat : ℝ) = ((idx % (N : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.emod_nonneg idx (Nat.cast_ne_zero.mpr hN.ne'))
  have hshiftA : bondLeft b + (q : ℝ) = (idx : ℝ) * atomSpacing N := by
    dsimp only [b]; rw [modAtomBond_def, bondLeft_def]; dsimp only; rw [hnat]
    have h1 : ((idx % (N : ℤ) + (N : ℤ) * q : ℤ) : ℝ) * atomSpacing N =
        ((idx % (N : ℤ) : ℤ) : ℝ) * atomSpacing N + (q : ℝ) := by
      push_cast
      rw [add_mul, mul_comm (N : ℝ) (q : ℝ), mul_assoc, mul_atomSpacing_cancel hN, mul_one]
    have hidx : ((idx % (N : ℤ) + (N : ℤ) * q : ℤ) : ℝ) = (idx : ℝ) := by
      exact_mod_cast hmod_eq.symm
    rw [hidx] at h1; linarith
  refine ⟨hshiftA, ?_⟩
  rw [show bondRight b = bondLeft b + (b.range : ℝ) * atomSpacing N by
      rw [bondRight_def, bondLeft_def]; ring,
    show bondLeft b + (b.range : ℝ) * atomSpacing N + (q : ℝ) =
      (bondLeft b + (q : ℝ)) + (b.range : ℝ) * atomSpacing N by ring, hshiftA]
  push_cast; ring

private lemma setIntegral_modAtomBond_cont_split {N : ℕ} (M : QCMesh N) (idx : ℤ) (isNext : Bool)
    {L R : ℝ} (hAL : (idx : ℝ) * atomSpacing N ≤ L) (hLR : L ≤ R)
    (hRB : R ≤ ((idx + ((modAtomBond N M.hN idx isNext).range : ℤ) : ℤ) : ℝ) * atomSpacing N)
    (hLR_atom : Ioo L R ⊆ M.atomRegion) {G : ℝ → ℝ} (hper_g : Function.Periodic G 1)
    (hint_L : IntegrableOn G (Ioo ((idx : ℝ) * atomSpacing N) L ∩ M.contRegion) volume)
    (hint_R : IntegrableOn G (Ioo R (((idx + ((modAtomBond N M.hN idx isNext).range : ℤ) : ℤ) : ℝ) *
      atomSpacing N) ∩ M.contRegion) volume) :
    let b := modAtomBond N M.hN idx isNext
    let A := (idx : ℝ) * atomSpacing N
    let B := ((idx + (b.range : ℤ) : ℤ) : ℝ) * atomSpacing N
    (∫ x in bondIoo b ∩ M.contRegion, G x) =
      (∫ x in Ioo A L ∩ M.contRegion, G x) + (∫ x in Ioo R B ∩ M.contRegion, G x) := by
  intro b A B; let q : ℤ := idx / (N : ℤ)
  obtain ⟨hshiftA, hshiftB⟩ := modAtomBond_shift_endpoints M idx isNext
  have hper_a : Function.Periodic (· ∈ M.atomRegion) 1 :=
    fun z ↦ propext (M.mem_atomRegion_add_one z)
  have hshift_int : (∫ x in bondIoo b ∩ M.contRegion, G x) =
      ∫ x in Ioo A B ∩ M.contRegion, G x := by
    have hsub_pre : (fun x : ℝ ↦ x - (q : ℝ)) ⁻¹' (bondIoo b ∩ M.contRegion) =
        Ioo A B ∩ M.contRegion := by
      ext x; simp only [mem_preimage, mem_inter_iff, bondIoo_def, mem_Ioo]
      have hpc : x - (q : ℝ) ∈ M.contRegion ↔ x ∈ M.contRegion := by
        simp only [M.contRegion_def, mem_compl_iff]
        have := hper_a.int_mul q (x - (q : ℝ))
        simp only [mul_one, sub_add_cancel, eq_iff_iff] at this
        exact not_congr this.symm
      rw [hpc]; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3⟩⟩
    have hms_pre : MeasurableSet ((fun x : ℝ ↦ x - (q : ℝ)) ⁻¹' (bondIoo b ∩ M.contRegion)) :=
      (measurable_id.sub measurable_const)
        (by rw [bondIoo_def]; exact measurableSet_Ioo.inter M.measurableSet_contRegion)
    rw [← hsub_pre, ← (measurePreserving_sub_right volume (q : ℝ)).setIntegral_preimage_emb
      (measurableEmbedding_subRight (q : ℝ)) G (bondIoo b ∩ M.contRegion)]
    exact setIntegral_congr_fun hms_pre fun x _ ↦ by
      have hp := hper_g.int_mul q (x - (q : ℝ))
      simp only [mul_one, sub_add_cancel] at hp; exact hp.symm
  have hsplit_set : Ioo A B ∩ M.contRegion =ᵐ[volume]
      (Ioo A L ∩ M.contRegion) ∪ (Ioo R B ∩ M.contRegion) := by
    have hae_sub : (Ioo A L ∩ M.contRegion) ∪ (Ioo R B ∩ M.contRegion) ⊆
        Ioo A B ∩ M.contRegion := by
      rintro x (⟨⟨h1, h2⟩, hx⟩ | ⟨⟨h1, h2⟩, hx⟩)
      · exact ⟨⟨h1, lt_of_lt_of_le h2 (le_trans hLR hRB)⟩, hx⟩
      · exact ⟨⟨lt_of_le_of_lt (le_trans hAL hLR) h1, h2⟩, hx⟩
    have hdiff_sub : (Ioo A B ∩ M.contRegion) \
        ((Ioo A L ∩ M.contRegion) ∪ (Ioo R B ∩ M.contRegion)) ⊆ ({L, R} : Set ℝ) := by
      rintro x ⟨⟨⟨hxA, hxB⟩, hxc⟩, hnot⟩
      have hx1 : ¬ x < L := fun hlt ↦ hnot (Or.inl ⟨⟨hxA, hlt⟩, hxc⟩)
      have hx2 : ¬ R < x := fun hlt ↦ hnot (Or.inr ⟨⟨hlt, hxB⟩, hxc⟩)
      have hx3 : ¬ x ∈ Ioo L R := fun hlr ↦ (M.contRegion_def ▸ hxc) (hLR_atom hlr)
      simp only [mem_Ioo, not_and, not_lt] at hx3; simp only [mem_insert_iff, mem_singleton_iff]
      by_contra hne; push Not at hne
      exact absurd (lt_of_le_of_ne (not_lt.mp hx2) hne.2)
        (not_lt.mpr (hx3 (lt_of_le_of_ne (not_lt.mp hx1) (Ne.symm hne.1))))
    have hnull : volume ({L, R} : Set ℝ) = 0 :=
      (Set.toFinite ({L, R} : Set ℝ)).measure_zero volume
    exact ae_eq_set.mpr ⟨measure_mono_null hdiff_sub hnull,
      by rw [sdiff_eq_empty.mpr hae_sub, measure_empty]⟩
  rw [hshift_int, setIntegral_congr_set hsplit_set]
  exact setIntegral_union
    (Set.disjoint_left.mpr fun x ⟨⟨_, hx1⟩, _⟩ ⟨⟨hx2, _⟩, _⟩ ↦ by linarith)
    (measurableSet_Ioo.inter M.measurableSet_contRegion) hint_L hint_R

private lemma modAtomBond_geom_endpoints {N : ℕ} (M : QCMesh N) (idx : ℤ) (isNext : Bool)
    {L R : ℝ} (hAL : (idx : ℝ) * atomSpacing N ≤ L) (hLR : L ≤ R)
    (hRB : R ≤ ((idx + ((modAtomBond N M.hN idx isNext).range : ℤ) : ℤ) : ℝ) * atomSpacing N)
    (hcontL : Ioo ((idx : ℝ) * atomSpacing N) L ⊆ M.contRegion)
    (hcontR : Ioo R (((idx + ((modAtomBond N M.hN idx isNext).range : ℤ) : ℤ) : ℝ) *
      atomSpacing N) ⊆ M.contRegion)
    (hLR_atom : Ioo L R ⊆ M.atomRegion) :
    let b := modAtomBond N M.hN idx isNext; let q : ℤ := idx / (N : ℤ)
    Ioo (bondAtomLeft M b + (q : ℝ)) (bondAtomRight M b + (q : ℝ)) = Ioo L R ∧
    ((bondAtomLeft M b = bondAtomRight M b ∧ L = R) ∨
      (bondAtomLeft M b + (q : ℝ) = L ∧ bondAtomRight M b + (q : ℝ) = R ∧ L < R)) := by
  intro b q; obtain ⟨hshiftA, hshiftB⟩ := modAtomBond_shift_endpoints M idx isNext
  have hper_a : Function.Periodic (· ∈ M.atomRegion) 1 :=
    fun z ↦ propext (M.mem_atomRegion_add_one z)
  have him_eq : Ioo (bondAtomLeft M b + (q : ℝ)) (bondAtomRight M b + (q : ℝ)) = Ioo L R := by
    ext x; constructor
    · intro hx
      have hxb0 : x - (q : ℝ) ∈ bondIoo b ∩ M.atomRegion := by
        rw [bondIoo_inter_atomRegion]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hxb : x ∈ Ioo ((idx : ℝ) * atomSpacing N)
          (((idx + (b.range : ℤ) : ℤ) : ℝ) * atomSpacing N) := by
        rw [bondIoo_def] at hxb0; exact ⟨by linarith [hxb0.1.1], by linarith [hxb0.1.2]⟩
      have hxa : x ∈ M.atomRegion := by
        have := hper_a.int_mul q (x - (q : ℝ))
        simp only [mul_one, sub_add_cancel, eq_iff_iff] at this
        exact this.mpr hxb0.2
      have hx_ge : L ≤ x := le_of_not_gt fun hlt ↦ (M.contRegion_def ▸ hcontL ⟨hxb.1, hlt⟩) hxa
      have hx_le : x ≤ R := le_of_not_gt fun hlt ↦ (M.contRegion_def ▸ hcontR ⟨hlt, hxb.2⟩) hxa
      refine ⟨lt_of_le_of_ne hx_ge fun heq ↦ ?_, lt_of_le_of_ne hx_le fun heq ↦ ?_⟩
      · rcases eq_or_lt_of_le hAL with heqA | hAL_lt
        · have hLxb := heq ▸ hxb; rw [← heqA] at hLxb; exact lt_irrefl _ hLxb.1
        · obtain ⟨d, hd, hsub_d⟩ := Metric.isOpen_iff.mp (isOpen_atomRegion M) L (heq ▸ hxa)
          let δ : ℝ := min (d / 2) ((L - (idx : ℝ) * atomSpacing N) / 2)
          have hδ_pos : 0 < δ := lt_min (half_pos hd) (half_pos (sub_pos.mpr hAL_lt))
          have hz1 : L - δ ∈ Ioo ((idx : ℝ) * atomSpacing N) L :=
            ⟨by linarith [min_le_right (d / 2) ((L - (idx : ℝ) * atomSpacing N) / 2)],
              by linarith⟩
          have hz2 : dist (L - δ) L < d := by
            rw [Real.dist_eq, show (L - δ) - L = -δ by ring, abs_neg, abs_of_pos hδ_pos]
            linarith [min_le_left (d / 2) ((L - (idx : ℝ) * atomSpacing N) / 2)]
          exact (M.contRegion_def ▸ hcontL hz1) (hsub_d hz2)
      · rcases eq_or_lt_of_le hRB with heqB | hRB_lt
        · have hRxb := heq.symm ▸ hxb; rw [← heqB] at hRxb; exact lt_irrefl _ hRxb.2
        · obtain ⟨d, hd, hsub_d⟩ := Metric.isOpen_iff.mp (isOpen_atomRegion M) R (heq.symm ▸ hxa)
          let B := ((idx + (b.range : ℤ) : ℤ) : ℝ) * atomSpacing N
          let δ : ℝ := min (d / 2) ((B - R) / 2)
          have hδ_pos : 0 < δ := lt_min (half_pos hd) (half_pos (sub_pos.mpr hRB_lt))
          have hz1 : R + δ ∈ Ioo R B :=
            ⟨by linarith, by linarith [min_le_right (d / 2) ((B - R) / 2)]⟩
          have hz2 : dist (R + δ) R < d := by
            rw [Real.dist_eq, show (R + δ) - R = δ by ring, abs_of_pos hδ_pos]
            linarith [min_le_left (d / 2) ((B - R) / 2)]
          exact (M.contRegion_def ▸ hcontR hz1) (hsub_d hz2)
    · intro hx
      have hxb0 : x - (q : ℝ) ∈ bondIoo b ∩ M.atomRegion := ⟨by
          rw [bondIoo_def]; exact ⟨by linarith [hAL, hx.1], by linarith [hRB, hx.2]⟩,
        by have := hper_a.int_mul q (x - (q : ℝ))
           simp only [mul_one, sub_add_cancel, eq_iff_iff] at this
           exact this.mp (hLR_atom hx)⟩
      rw [bondIoo_inter_atomRegion] at hxb0; exact ⟨by linarith [hxb0.1], by linarith [hxb0.2]⟩
  refine ⟨him_eq, ?_⟩
  rcases lt_or_eq_of_le (bondAtomLeft_le_bondAtomRight M b) with hlt | heq
  · right; obtain ⟨hl, hr⟩ := eq_endpoints_of_Ioo_eq (by linarith) him_eq
    exact ⟨hl, hr, by linarith⟩
  · left; refine ⟨heq, le_antisymm hLR (not_lt.mp fun hltLR ↦ ?_)⟩
    have hm : (L + R) / 2 ∈ Ioo (bondAtomLeft M b + (q : ℝ)) (bondAtomRight M b + (q : ℝ)) :=
      him_eq ▸ ⟨by linarith, by linarith⟩
    linarith [hm.1, hm.2]

/-- **Unified Bond-Splitting Energy Theorem** (reused by both `StoredResidual` and
`ErrorEstimates` Lemma 10): gives exact formulas for `b.range * D_b y_h`, `|b ∩ Ω_a|`,
`qcAtomBondEnergy`, and `qcContBondEnergy` on `b = modAtomBond N M.hN idx isNext`. -/
theorem modAtomBond_energy_split {N : ℕ} (M : QCMesh N) (φ : ℝ → ℝ) {F : ℝ} {y_h : ℝ → ℝ}
    (hy : IsQCDeform M F y_h) (idx : ℤ) (isNext : Bool) {L R : ℝ}
    (hAL : (idx : ℝ) * atomSpacing N ≤ L) (hLR : L ≤ R)
    (hRB : R ≤ ((idx + ((modAtomBond N M.hN idx isNext).range : ℤ) : ℤ) : ℝ) * atomSpacing N)
    {kL : Fin M.K} (mL : ℤ) (hcL : M.isContinuumElem kL)
    (hsubL : Ioo ((idx : ℝ) * atomSpacing N) L ⊆
      Ioo (M.nodes kL.castSucc + (mL : ℝ)) (M.nodes kL.succ + (mL : ℝ)))
    {kR : Fin M.K} (mR : ℤ) (hcR : M.isContinuumElem kR)
    (hsubR : Ioo R (((idx + ((modAtomBond N M.hN idx isNext).range : ℤ) : ℤ) : ℝ) *
      atomSpacing N) ⊆ Ioo (M.nodes kR.castSucc + (mR : ℝ)) (M.nodes kR.succ + (mR : ℝ)))
    (hLR_atom : Ioo L R ⊆ M.atomRegion) :
    let b := modAtomBond N M.hN idx isNext
    let A := (idx : ℝ) * atomSpacing N
    let B := ((idx + (b.range : ℤ) : ℤ) : ℝ) * atomSpacing N
    let r : ℝ := (b.range : ℝ)
    (r * bondDiffQuot b y_h = (y_h B - y_h A) / atomSpacing N) ∧
    (bondAtomRight M b - bondAtomLeft M b = R - L) ∧
    (qcAtomBondEnergy M φ y_h b = ((R - L) / r) * φ (r * intervalDiffQuot L R y_h)) ∧
    (qcContBondEnergy M φ y_h b = (1 / r) * ((L - A) * φ (r * qcElemSlope M y_h kL) +
      (B - R) * φ (r * qcElemSlope M y_h kR))) := by
  intro b A B r
  have hε := atomSpacing_pos M.hN; let q : ℤ := idx / (N : ℤ)
  obtain ⟨hshiftA, hshiftB⟩ := modAtomBond_shift_endpoints M idx isNext
  have hr_pos : 0 < r := Nat.cast_pos.mpr b.range_pos
  have hBA_len : B - A = r * atomSpacing N := by dsimp only [A, B, r]; push_cast; ring
  obtain ⟨u, hu, hy_eq⟩ := (isQCDeform_def M F y_h).mp hy
  have hy_shift : ∀ z, y_h (z + (q : ℝ)) = y_h z + F * (q : ℝ) := fun z ↦ by
    have hs := hu.periodic.int_mul q z; simp only [mul_one] at hs
    rw [hy_eq (z + (q : ℝ)), hy_eq z, hs]; ring
  have hdq_y : r * bondDiffQuot b y_h = (y_h B - y_h A) / atomSpacing N := by
    rw [bondDiffQuot_def, intervalDiffQuot_of_lt (bondLeft_lt_bondRight b),
      show bondRight b - bondLeft b = B - A by linarith, hBA_len]
    have hy1 : y_h B - y_h A = y_h (bondRight b) - y_h (bondLeft b) := by
      dsimp only [A, B]; rw [← hshiftB, ← hshiftA, hy_shift, hy_shift]; ring
    rw [← hy1]; dsimp only [r]; rw [mul_div_assoc', mul_div_mul_left _ _ hr_pos.ne']
  have hcontL : Ioo A L ⊆ M.contRegion := hsubL.trans (M.cell_subset_contRegion hcL mL)
  have hcontR : Ioo R B ⊆ M.contRegion := hsubR.trans (M.cell_subset_contRegion hcR mR)
  obtain ⟨_, hcases⟩ := modAtomBond_geom_endpoints M idx isNext hAL hLR hRB hcontL hcontR hLR_atom
  have hlen_atom : bondAtomRight M b - bondAtomLeft M b = R - L := by
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2, _⟩ <;> linarith
  have hatom_energy : qcAtomBondEnergy M φ y_h b =
      ((R - L) / r) * φ (r * intervalDiffQuot L R y_h) := by
    rw [qcAtomBondEnergy_def]
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2, hlt⟩
    · rw [h1, h2, sub_self, sub_self, zero_div, zero_mul, zero_mul]
    · have h12 : bondAtomLeft M b < bondAtomRight M b := by linarith
      rw [hlen_atom, intervalDiffQuot_of_lt h12, intervalDiffQuot_of_lt hlt,
        show y_h R - y_h L = y_h (bondAtomRight M b) - y_h (bondAtomLeft M b) by
          rw [← h1, ← h2, hy_shift, hy_shift]; ring, hlen_atom]
  have hper_dy : ∀ x, deriv y_h (x + 1) = deriv y_h x := fun x ↦ by
    have hs := deriv_comp_add_const y_h 1 x
    rw [show (fun t ↦ y_h (t + 1)) = fun t ↦ y_h t + F from
      funext fun t ↦ by have hp := hu.periodic t; rw [hy_eq (t + 1), hy_eq t, hp]; ring,
      deriv_add_const] at hs; exact hs.symm
  let Ge : ℝ → ℝ := fun x ↦ φ (r * deriv y_h x)
  have hpiece : ∀ {k : Fin M.K} (mk : ℤ) {P Q : ℝ}, P ≤ Q →
      Ioo P Q ⊆ Ioo (M.nodes k.castSucc + (mk : ℝ)) (M.nodes k.succ + (mk : ℝ)) →
      M.isContinuumElem k → IntegrableOn Ge (Ioo P Q ∩ M.contRegion) volume ∧
        (∫ x in Ioo P Q ∩ M.contRegion, Ge x) = (Q - P) * φ (r * qcElemSlope M y_h k) := by
    intro k mk P Q hPQ hsub hc
    rcases eq_or_lt_of_le hPQ with rfl | hlt
    · simp
    · rw [inter_eq_left.mpr (hsub.trans (M.cell_subset_contRegion hc mk))]
      have hGe_on : ∀ x ∈ Ioo P Q, Ge x = φ (r * qcElemSlope M y_h k) := fun x hx ↦ by
        simp only [Ge, (hasDerivAt_qcDeform_on_cell M hy mk k (hsub hx)).deriv]
      refine ⟨(integrableOn_const (hs := measure_Ioo_lt_top.ne)).congr_fun
        (fun x hx ↦ (hGe_on x hx).symm) measurableSet_Ioo, ?_⟩
      rw [setIntegral_congr_fun measurableSet_Ioo hGe_on, setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioo_of_le hlt.le]
  have hL := hpiece mL hAL hsubL hcL; have hR := hpiece mR hRB hsubR hcR
  refine ⟨hdq_y, hlen_atom, hatom_energy, ?_⟩
  rw [qcContBondEnergy_def, setIntegral_modAtomBond_cont_split M idx isNext hAL hLR hRB hLR_atom
    (fun x ↦ by simp only [Ge, hper_dy x]) hL.1 hR.1, hL.2, hR.2]

private lemma setIntegral_cont_piece {N : ℕ} (M : QCMesh N) (φ : ℝ → ℝ) {F : ℝ} {y_h v : ℝ → ℝ}
    (hy : IsQCDeform M F y_h) (hv : IsAtomisticDisp N v) (r : ℝ) {k : Fin M.K} (m : ℤ)
    {A B : ℝ} (hAB : A < B)
    (hsub : Ioo A B ⊆ Ioo (M.nodes k.castSucc + (m : ℝ)) (M.nodes k.succ + (m : ℝ))) :
    (∫ x in Ioo A B, deriv φ (r * deriv y_h x) * (r * deriv v x)) =
      r * deriv φ (r * qcElemSlope M y_h k) * (v B - v A) := by
  have hae : ∀ᵐ x ∂volume, x ∈ Ioo A B →
      deriv φ (r * deriv y_h x) * (r * deriv v x) =
      (r * deriv φ (r * qcElemSlope M y_h k)) * atomInterpDeriv N v x := by
    filter_upwards [deriv_atomDisp_ae hv] with x hxv hx
    rw [(hasDerivAt_qcDeform_on_cell M hy m k (hsub hx)).deriv, hxv]; ring
  rw [setIntegral_congr_ae measurableSet_Ioo hae, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hAB.le, intervalIntegral.integral_const_mul,
    ← (hv.isH1Periodic.isH1OnInterval hAB.le).sub_eq_integral ⟨le_rfl, hAB.le⟩ ⟨hAB.le, le_rfl⟩]

/-- **Unified Bond-Splitting Theorem** (reused by `StoredResidual` Theorem 1 and `ErrorEstimates`
Lemma 10): extends `modAtomBond_energy_split` with the exact `bondStoredResidual` split. -/
theorem modAtomBond_atom_cont_split {N : ℕ} (M : QCMesh N) (φ : ℝ → ℝ) {F : ℝ}
    {y_h v : ℝ → ℝ} (hy : IsQCDeform M F y_h) (hv : IsAtomisticDisp N v)
    (idx : ℤ) (isNext : Bool) {L R : ℝ} (hAL : (idx : ℝ) * atomSpacing N ≤ L) (hLR : L ≤ R)
    (hRB : R ≤ ((idx + ((modAtomBond N M.hN idx isNext).range : ℤ) : ℤ) : ℝ) * atomSpacing N)
    {kL : Fin M.K} (mL : ℤ) (hcL : M.isContinuumElem kL)
    (hsubL : Ioo ((idx : ℝ) * atomSpacing N) L ⊆
      Ioo (M.nodes kL.castSucc + (mL : ℝ)) (M.nodes kL.succ + (mL : ℝ)))
    {kR : Fin M.K} (mR : ℤ) (hcR : M.isContinuumElem kR)
    (hsubR : Ioo R (((idx + ((modAtomBond N M.hN idx isNext).range : ℤ) : ℤ) : ℝ) *
      atomSpacing N) ⊆ Ioo (M.nodes kR.castSucc + (mR : ℝ)) (M.nodes kR.succ + (mR : ℝ)))
    (hLR_atom : Ioo L R ⊆ M.atomRegion) :
    let b := modAtomBond N M.hN idx isNext
    let A := (idx : ℝ) * atomSpacing N
    let B := ((idx + (b.range : ℤ) : ℤ) : ℝ) * atomSpacing N
    let r : ℝ := (b.range : ℝ)
    let dyAB : ℝ := (y_h B - y_h A) / atomSpacing N
    (r * bondDiffQuot b y_h = dyAB) ∧
    (bondAtomRight M b - bondAtomLeft M b = R - L) ∧
    (qcAtomBondEnergy M φ y_h b = ((R - L) / r) * φ (r * intervalDiffQuot L R y_h)) ∧
    (qcContBondEnergy M φ y_h b = (1 / r) * ((L - A) * φ (r * qcElemSlope M y_h kL) +
      (B - R) * φ (r * qcElemSlope M y_h kR))) ∧
    (bondStoredResidual M φ y_h v b =
      deriv φ dyAB * (v B - v A) -
      (R - L) * deriv φ (r * intervalDiffQuot L R y_h) * intervalDiffQuot L R v -
      deriv φ (r * qcElemSlope M y_h kL) * (v L - v A) -
      deriv φ (r * qcElemSlope M y_h kR) * (v B - v R)) := by
  intro b A B r dyAB
  have hes := modAtomBond_energy_split M φ hy idx isNext hAL hLR hRB mL hcL hsubL mR hcR hsubR
    hLR_atom
  have hε := atomSpacing_pos M.hN; let q : ℤ := idx / (N : ℤ)
  obtain ⟨hshiftA, hshiftB⟩ := modAtomBond_shift_endpoints M idx isNext
  have hr_pos : 0 < r := Nat.cast_pos.mpr b.range_pos
  have hBA_len : B - A = r * atomSpacing N := by dsimp only [A, B, r]; push_cast; ring
  obtain ⟨u, hu, hy_eq⟩ := (isQCDeform_def M F y_h).mp hy
  have hy_shift : ∀ z, y_h (z + (q : ℝ)) = y_h z + F * (q : ℝ) := fun z ↦ by
    have hs := hu.periodic.int_mul q z; simp only [mul_one] at hs
    rw [hy_eq (z + (q : ℝ)), hy_eq z, hs]; ring
  have hv_shift : ∀ z, v (z + (q : ℝ)) = v z := fun z ↦ by
    simpa [mul_one] using hv.periodic.int_mul q z
  have hdv_b : atomSpacing N * (r * bondDiffQuot b v) = v B - v A := by
    rw [bondDiffQuot_def, intervalDiffQuot_of_lt (bondLeft_lt_bondRight b),
      show bondRight b - bondLeft b = B - A by linarith, hBA_len]
    dsimp only [A, B]; rw [← hshiftB, ← hshiftA, hv_shift, hv_shift]; dsimp only [r]
    rw [mul_div_assoc', mul_div_mul_left _ _ hr_pos.ne', mul_div_cancel₀ _ hε.ne']
  have hcontL : Ioo A L ⊆ M.contRegion := hsubL.trans (M.cell_subset_contRegion hcL mL)
  have hcontR : Ioo R B ⊆ M.contRegion := hsubR.trans (M.cell_subset_contRegion hcR mR)
  obtain ⟨_, hcases⟩ := modAtomBond_geom_endpoints M idx isNext hAL hLR hRB hcontL hcontR hLR_atom
  have hatom_res : (bondAtomRight M b - bondAtomLeft M b) *
      deriv φ (r * intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b) y_h) *
      intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b) v =
      (R - L) * deriv φ (r * intervalDiffQuot L R y_h) * intervalDiffQuot L R v := by
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2, hlt⟩
    · rw [h1, h2, sub_self, sub_self]; ring
    · have h12 : bondAtomLeft M b < bondAtomRight M b := by linarith
      rw [hes.2.1, intervalDiffQuot_of_lt h12, intervalDiffQuot_of_lt hlt,
        intervalDiffQuot_of_lt h12, intervalDiffQuot_of_lt hlt,
        show y_h R - y_h L = y_h (bondAtomRight M b) - y_h (bondAtomLeft M b) by
          rw [← h1, ← h2, hy_shift, hy_shift]; ring,
        show v R - v L = v (bondAtomRight M b) - v (bondAtomLeft M b) by
          rw [← h1, ← h2, hv_shift, hv_shift], hes.2.1]
  have hper_dy : ∀ x, deriv y_h (x + 1) = deriv y_h x := fun x ↦ by
    have hs := deriv_comp_add_const y_h 1 x
    rw [show (fun t ↦ y_h (t + 1)) = fun t ↦ y_h t + F from
      funext fun t ↦ by have hp := hu.periodic t; rw [hy_eq (t + 1), hy_eq t, hp]; ring,
      deriv_add_const] at hs; exact hs.symm
  have hper_dv : ∀ x, deriv v (x + 1) = deriv v x := fun x ↦ by
    have hs := deriv_comp_add_const v 1 x
    rw [show (fun t ↦ v (t + 1)) = v from funext fun t ↦ hv.periodic t] at hs; exact hs.symm
  let Gr : ℝ → ℝ := fun x ↦ deriv φ (r * deriv y_h x) * (r * deriv v x)
  have hint_piece : ∀ {k : Fin M.K} (mk : ℤ) {P Q : ℝ}, P ≤ Q →
      Ioo P Q ⊆ Ioo (M.nodes k.castSucc + (mk : ℝ)) (M.nodes k.succ + (mk : ℝ)) →
      M.isContinuumElem k → IntegrableOn Gr (Ioo P Q ∩ M.contRegion) volume ∧
        (∫ x in Ioo P Q ∩ M.contRegion, Gr x) =
          r * deriv φ (r * qcElemSlope M y_h k) * (v Q - v P) := by
    intro k mk P Q hPQ hsub hc
    rcases eq_or_lt_of_le hPQ with rfl | hlt
    · simp
    · rw [inter_eq_left.mpr (hsub.trans (M.cell_subset_contRegion hc mk))]
      have hae : (fun x ↦ (deriv φ (r * qcElemSlope M y_h k) * r) * atomInterpDeriv N v x) =ᵐ[
          volume.restrict (Ioo P Q)] Gr := by
        rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
        filter_upwards [deriv_atomDisp_ae hv] with x hxv hx
        simp only [Gr]; rw [(hasDerivAt_qcDeform_on_cell M hy mk k (hsub hx)).deriv, hxv]; ring
      exact ⟨MeasureTheory.IntegrableOn.congr_fun_ae
          ((hv.isH1Periodic.isH1OnInterval hlt.le).integrableOn.const_mul _) hae,
        setIntegral_cont_piece M φ hy hv r mk hlt hsub⟩
  have hL := hint_piece mL hAL hsubL hcL; have hR := hint_piece mR hRB hsubR hcR
  have hcont_res : (1 / r) * ∫ x in bondIoo b ∩ M.contRegion,
      deriv φ (r * deriv y_h x) * (r * deriv v x) =
      deriv φ (r * qcElemSlope M y_h kL) * (v L - v A) +
      deriv φ (r * qcElemSlope M y_h kR) * (v B - v R) := by
    rw [setIntegral_modAtomBond_cont_split M idx isNext hAL hLR hRB hLR_atom
      (fun x ↦ by simp only [Gr, hper_dy x, hper_dv x]) hL.1 hR.1, hL.2, hR.2]
    change (1 / r) * (r * deriv φ (r * qcElemSlope M y_h kL) * (v L - v A) +
      r * deriv φ (r * qcElemSlope M y_h kR) * (v B - v R)) = _
    field_simp [hr_pos.ne']
  refine ⟨hes.1, hes.2.1, hes.2.2.1, hes.2.2.2, ?_⟩
  rw [bondStoredResidual_def, mul_assoc (atomSpacing N), mul_comm (deriv φ _), ← mul_assoc, hdv_b,
    mul_comm (v B - v A), hes.1, hatom_res, show (b.range : ℝ) = r from rfl, hcont_res]; ring

/-- Minimum length `2 * ε` of any continuum element `[x^h_k, x^h_{k+1}]`. -/
theorem cont_node_cell_bounds {N : ℕ} (M : QCMesh N) {k : Fin M.K}
    (hk : M.isContinuumElem k) : 2 * atomSpacing N ≤ M.nodes k.succ - M.nodes k.castSucc :=
  M.continuum_elem_len k fun i hi ↦
    (M.isContinuumElem_def k).mp hk ((M.isAtomElem_def k).mpr ⟨i, hi⟩)

private lemma no_aligned_node_between {N : ℕ} (M : QCMesh N) (halign : M.AtomInteriorAligned)
    (i : Fin M.M) {k q : Fin (M.K + 1)} (hk : (M.La i).val ≤ k.val) (hq : q.val ≤ (M.Ra i).val)
    (hkq : k < q) {m : ℤ} (hlo : ((m - 1 : ℤ) : ℝ) * atomSpacing N ≤ M.nodes k)
    (hhi : M.nodes q ≤ (m : ℝ) * atomSpacing N) : k.val + 1 = q.val := by
  have hε := atomSpacing_pos M.hN; by_contra hne
  have hmid : k.val + 1 < q.val := by have := Fin.lt_def.mp hkq; omega
  let r : Fin (M.K + 1) := ⟨k.val + 1, by omega⟩
  obtain ⟨ℓ, hℓ⟩ := (QCMesh.atomInteriorAligned_def M).mp halign i r
    (by dsimp [r]; omega) (by dsimp [r]; omega)
  have hlt1 := M.strictMono (Fin.lt_def.mpr (by simp [r]) : k < r)
  have hlt2 := M.strictMono (Fin.lt_def.mpr (by simpa [r] using hmid) : r < q)
  rw [hℓ] at hlt1 hlt2
  have h1 : m - 1 < ℓ := by
    rw [← Int.cast_lt (R := ℝ)]; exact (mul_lt_mul_iff_left₀ hε).mp (lt_of_le_of_lt hlo hlt1)
  have h2 : ℓ < m := by
    rw [← Int.cast_lt (R := ℝ)]; exact (mul_lt_mul_iff_left₀ hε).mp (lt_of_lt_of_le hlt2 hhi)
  omega

/-- Exact atomistic lattice coordinates for the first two elements right of `La_i`. -/
theorem laNode_atom_nodes {N : ℕ} (M : QCMesh N) (halign : M.AtomInteriorAligned) (i : Fin M.M) :
    let p := laNode M i; let ℓ := nodeAtomIndex M p.succ
    let p1 := qcNextElem M p; let p2 := qcNextElem M p1
    p1.val = (M.La i).val ∧ p2.val = (M.La i).val + 1 ∧
    M.nodes p1.succ = ((ℓ + 1 : ℤ) : ℝ) * atomSpacing N ∧
    M.nodes p2.succ = ((ℓ + 2 : ℤ) : ℝ) * atomSpacing N ∧
    qcNextShift M p = 0 ∧ qcNextShift M p1 = 0 ∧
    Ioo (M.nodes (M.La i)) (((ℓ + 2 : ℤ) : ℝ) * atomSpacing N) ⊆ M.atomRegion := by
  intro p ℓ p1 p2
  have hε := atomSpacing_pos M.hN; have hθ := nodeAtomFrac_mem_Ico M p.succ
  have hx := nodes_eq_nodeAtomIndex_add_nodeAtomFrac M p.succ
  have hLa_lt_Ra := M.La_lt_Ra i; have hRa_lt_K := M.Ra_lt_K i; have hLa_pos := M.La_pos i
  have hLa2 : (M.La i).val + 2 ≤ (M.Ra i).val := M.La_add_two_le_Ra i
  have hp_val : p.val = (M.La i).val - 1 := by dsimp [p]; rw [laNode_def]
  have hp1_val : p1.val = (M.La i).val := by
    dsimp [p1]; rw [qcNextElem_def, dite_eq_left (by omega)]; simp [hp_val]; omega
  have hp2_val : p2.val = (M.La i).val + 1 := by
    dsimp [p2]; rw [qcNextElem_def, dite_eq_left (by omega)]; simp [hp1_val]
  have hsh0 : qcNextShift M p = 0 := by rw [qcNextShift_def, ite_eq_left (by omega)]
  have hsh1 : qcNextShift M p1 = 0 := by rw [qcNextShift_def, ite_eq_left (by omega)]
  have hle_ra : ((ℓ + 2 : ℤ) : ℝ) * atomSpacing N ≤ M.nodes (M.Ra i) := by
    have hw := M.atom_subinterval_width i
    rw [← laNode_succ M i, show (laNode M i) = p from rfl, hx] at hw
    have h0 : 0 ≤ nodeAtomFrac M p.succ * atomSpacing N := mul_nonneg hθ.1 hε.le
    push_cast; linarith
  have hm1_in : ((ℓ + 1 : ℤ) : ℝ) * atomSpacing N ∈
      Ioo (M.nodes (M.La i)) (M.nodes (M.Ra i)) := by
    refine ⟨?_, lt_of_lt_of_le (mul_lt_mul_of_pos_right (by push_cast; linarith) hε) hle_ra⟩
    rw [← laNode_succ M i, show laNode M i = p from rfl, hx]
    have h1 := mul_lt_mul_of_pos_right hθ.2 hε; push_cast; linarith
  obtain ⟨q1, hq1⟩ := M.atom_mem_nodes i (ℓ + 1) hm1_in
  have hq1_lt := M.strictMono.lt_iff_lt.mp (hq1 ▸ hm1_in.1)
  have hlo_m1 : ((ℓ + 1 - 1 : ℤ) : ℝ) * atomSpacing N ≤ M.nodes (M.La i) := by
    rw [show ((ℓ + 1 - 1 : ℤ) : ℝ) = (ℓ : ℝ) by push_cast; ring,
      ← laNode_succ M i, show laNode M i = p from rfl, hx]
    have h0 := mul_nonneg hθ.1 hε.le; linarith
  have hq1_eq : (M.La i).val + 1 = q1.val :=
    no_aligned_node_between M halign i le_rfl (M.strictMono.lt_iff_lt.mp (hq1 ▸ hm1_in.2)).le
      hq1_lt hlo_m1 hq1.le
  have hp1_node : M.nodes p1.succ = ((ℓ + 1 : ℤ) : ℝ) * atomSpacing N := by
    rw [← hq1]; congr 1; ext; simp [hp1_val, ← hq1_eq]
  have hp2_node : M.nodes p2.succ = ((ℓ + 2 : ℤ) : ℝ) * atomSpacing N := by
    rcases eq_or_lt_of_le hle_ra with heq | hlt
    · have hRa_eq := no_aligned_node_between M halign i (k := q1) (q := M.Ra i)
        (Fin.lt_def.mp hq1_lt).le le_rfl (M.strictMono.lt_iff_lt.mp (hq1 ▸ hm1_in.2)) (m := ℓ + 2)
        (by rw [show ((ℓ + 2 - 1 : ℤ) : ℝ) = ((ℓ + 1 : ℤ) : ℝ) by push_cast; ring, ← hq1])
        heq.symm.le
      rw [show p2.succ = M.Ra i by ext; simp [hp2_val, hq1_eq, hRa_eq], heq]
    · have hm2_in : ((ℓ + 2 : ℤ) : ℝ) * atomSpacing N ∈
          Ioo (M.nodes (M.La i)) (M.nodes (M.Ra i)) :=
        ⟨lt_trans hm1_in.1 (mul_lt_mul_of_pos_right (by push_cast; linarith) hε), hlt⟩
      obtain ⟨q2, hq2⟩ := M.atom_mem_nodes i (ℓ + 2) hm2_in
      have hq2_eq := no_aligned_node_between M halign i (k := q1) (q := q2)
        (Fin.lt_def.mp hq1_lt).le (M.strictMono.lt_iff_lt.mp (hq2 ▸ hm2_in.2)).le
        (M.strictMono.lt_iff_lt.mp (by
          rw [hq1, hq2]; exact mul_lt_mul_of_pos_right (by push_cast; linarith) hε))
        (m := ℓ + 2) (by rw [show ((ℓ + 2 - 1 : ℤ) : ℝ) = ((ℓ + 1 : ℤ) : ℝ) by push_cast; ring,
          ← hq1])
        hq2.le
      rw [← hq2]; congr 1; ext; simp [hp2_val, hq1_eq, hq2_eq]
  exact ⟨hp1_val, hp2_val, hp1_node, hp2_node, hsh0, hsh1,
    atomSubinterval_shift_subset_atomRegion M i 0 (by simp) (by simpa using hle_ra)⟩

/-- Exact atomistic lattice coordinates immediately left of `Ra_i`. -/
theorem raNode_atom_nodes {N : ℕ} (M : QCMesh N) (halign : M.AtomInteriorAligned) (i : Fin M.M) :
    let p := raNode M i; let ℓ := nodeAtomIndex M p.succ
    let θ := nodeAtomFrac M p.succ; let p_prev := qcPrevElem M p
    0 < p.val ∧ p_prev.val + 1 = p.val ∧
    Ioo (((ℓ - 1 : ℤ) : ℝ) * atomSpacing N) (M.nodes (M.Ra i)) ⊆ M.atomRegion ∧
    (θ = 0 → M.nodes p.castSucc = ((ℓ - 1 : ℤ) : ℝ) * atomSpacing N) ∧
    (0 < θ → M.nodes p.castSucc = (ℓ : ℝ) * atomSpacing N ∧
      M.nodes p_prev.castSucc = ((ℓ - 1 : ℤ) : ℝ) * atomSpacing N) := by
  intro p ℓ θ p_prev
  have hε := atomSpacing_pos M.hN; have hθ := nodeAtomFrac_mem_Ico M p.succ
  have hx := nodes_eq_nodeAtomIndex_add_nodeAtomFrac M p.succ
  have hLa2 : (M.La i).val + 2 ≤ (M.Ra i).val := M.La_add_two_le_Ra i
  have hLa_pos := M.La_pos i; have hRa_lt_K := M.Ra_lt_K i
  have hp_pos : 0 < p.val := by dsimp [p]; rw [raNode_def]; dsimp only; omega
  have hp_prev : p_prev.val + 1 = p.val := by
    dsimp [p_prev]; rw [qcPrevElem_def, ite_eq_right hp_pos.ne']; dsimp only; omega
  have hle_la : M.nodes (M.La i) ≤ ((ℓ - 2 : ℤ) : ℝ) * atomSpacing N + θ * atomSpacing N := by
    have hw := M.atom_subinterval_width i
    rw [← raNode_succ M i, show raNode M i = p from rfl, hx] at hw
    push_cast; linarith
  have hm1_in : ((ℓ - 1 : ℤ) : ℝ) * atomSpacing N ∈
      Ioo (M.nodes (M.La i)) (M.nodes (M.Ra i)) := by
    refine ⟨?_, ?_⟩
    · have hlt := mul_lt_mul_of_pos_right hθ.2 hε
      rw [one_mul] at hlt; push_cast at hle_la ⊢; linarith
    · rw [← raNode_succ M i, show raNode M i = p from rfl, hx]
      have h0 := mul_nonneg hθ.1 hε.le; push_cast; linarith
  obtain ⟨q1, hq1⟩ := M.atom_mem_nodes i (ℓ - 1) hm1_in
  have hq1_lo := (M.strictMono.lt_iff_lt.mp (hq1 ▸ hm1_in.1)).le
  refine ⟨hp_pos, hp_prev, atomSubinterval_shift_subset_atomRegion M i 0
      (by simpa using hm1_in.1.le) (by simp), fun hθ0 ↦ ?_, fun hθ_pos ↦ ?_⟩
  · have hRa_eq : M.nodes (M.Ra i) = (ℓ : ℝ) * atomSpacing N := by
      rw [← raNode_succ M i, show raNode M i = p from rfl, hx,
        show nodeAtomFrac M p.succ = θ from rfl, hθ0, add_zero]
    have hq1_eq := no_aligned_node_between M halign i hq1_lo le_rfl
      (M.strictMono.lt_iff_lt.mp (hq1 ▸ hm1_in.2)) (m := ℓ) (by rw [← hq1]) hRa_eq.le
    rw [← hq1]; congr 1; ext; simp [p, raNode_def]; omega
  · have hm0_in : (ℓ : ℝ) * atomSpacing N ∈ Ioo (M.nodes (M.La i)) (M.nodes (M.Ra i)) := by
      refine ⟨lt_trans hm1_in.1 (mul_lt_mul_of_pos_right (by push_cast; linarith) hε), ?_⟩
      rw [← raNode_succ M i, show raNode M i = p from rfl, hx]
      have hpos := mul_pos hθ_pos hε; linarith
    obtain ⟨q2, hq2⟩ := M.atom_mem_nodes i ℓ hm0_in
    have hq2_eq := no_aligned_node_between M halign i
      (M.strictMono.lt_iff_lt.mp (hq2 ▸ hm0_in.1)).le le_rfl
      (M.strictMono.lt_iff_lt.mp (hq2 ▸ hm0_in.2)) (m := ℓ + 1)
      (by rw [show ((ℓ + 1 - 1 : ℤ) : ℝ) = (ℓ : ℝ) by push_cast; ring, ← hq2])
      (by rw [← raNode_succ M i, show raNode M i = p from rfl, hx]
          have hlt := mul_lt_mul_of_pos_right hθ.2 hε; push_cast; linarith)
    have hq1_eq := no_aligned_node_between M halign i hq1_lo
      (M.strictMono.lt_iff_lt.mp (hq2 ▸ hm0_in.2)).le (M.strictMono.lt_iff_lt.mp (by
        rw [hq1, hq2]; exact mul_lt_mul_of_pos_right (by push_cast; linarith) hε))
      (m := ℓ) (by rw [← hq1]) hq2.le
    exact ⟨by rw [← hq2]; congr 1; ext; simp [p, raNode_def]; omega,
      by rw [← hq1]; congr 1; ext; simp [p, raNode_def] at hq2_eq hp_prev ⊢; omega⟩

/-- Difference across one atomistic interval `(kε, (k+1)ε)` in terms of `atomStrain`. -/
theorem atomStrain_one {N : ℕ} (hN : 0 < N) (v : ℝ → ℝ) (k : ℤ) :
    v (((k + 1 : ℤ) : ℝ) * atomSpacing N) - v ((k : ℝ) * atomSpacing N) =
      atomSpacing N * atomStrain N (atomVec N v) (k + 1) := by
  simp only [atomStrain_apply, atomVec_apply]
  rw [show ((k + 1 - 1 : ℤ) : ℝ) = (k : ℝ) by push_cast; ring]
  field_simp [(atomSpacing_pos hN).ne']

/-- Difference across two atomistic intervals `(kε, (k+2)ε)` in terms of `atomStrain`. -/
theorem atomStrain_sum_two {N : ℕ} (hN : 0 < N) (v : ℝ → ℝ) (k : ℤ) :
    v (((k + 2 : ℤ) : ℝ) * atomSpacing N) - v ((k : ℝ) * atomSpacing N) =
      atomSpacing N * (atomStrain N (atomVec N v) (k + 1) +
        atomStrain N (atomVec N v) (k + 2)) := by
  have h1 := atomStrain_one hN v k; have h2 := atomStrain_one hN v (k + 1)
  rw [show ((k + 1 + 1 : ℤ) : ℝ) = ((k + 2 : ℤ) : ℝ) by push_cast; ring,
    show (k + 1 + 1 : ℤ) = k + 2 by omega] at h2; linarith

/-- Splitting of an atomistic `P₁` displacement `v` at `x = (k + θ) ε` (`θ ∈ [0, 1)`). -/
theorem linear_split_v {N : ℕ} (hN : 0 < N) (v : ℝ → ℝ) (k : ℤ) (θ x : ℝ)
    (hθ : θ ∈ Ico (0 : ℝ) 1) (hx : x = ((k : ℝ) + θ) * atomSpacing N)
    (hv : IsAtomisticDisp N v) :
    v x - v ((k : ℝ) * atomSpacing N) = θ * (atomSpacing N * atomStrain N (atomVec N v) (k + 1)) ∧
    v (((k + 1 : ℤ) : ℝ) * atomSpacing N) - v x =
      (1 - θ) * (atomSpacing N * atomStrain N (atomVec N v) (k + 1)) := by
  have hε := atomSpacing_pos hN
  have hico : x ∈ Ico ((k : ℝ) * atomSpacing N) (((k + 1 : ℤ) : ℝ) * atomSpacing N) := by
    rw [hx]; exact ⟨mul_le_mul_of_nonneg_right (by linarith [hθ.1]) hε.le,
      mul_lt_mul_of_pos_right (by push_cast; linarith [hθ.2]) hε⟩
  have hvx : v x = v ((k : ℝ) * atomSpacing N) +
      θ * (v (((k + 1 : ℤ) : ℝ) * atomSpacing N) - v ((k : ℝ) * atomSpacing N)) := by
    conv_lhs => rw [← hv.interp_eq, atomInterp_eq_on_Ico hN v k hico, endpointAffineInterp_apply]
    rw [show (((k + 1 : ℤ) : ℝ) * atomSpacing N) - (k : ℝ) * atomSpacing N = atomSpacing N by
        push_cast; ring,
      show x - (k : ℝ) * atomSpacing N = θ * atomSpacing N by rw [hx]; ring,
      mul_div_cancel_right₀ _ hε.ne']
  have hs := atomStrain_one hN v k; rw [hvx]; exact ⟨by rw [← hs]; ring, by rw [← hs]; ring⟩

/-- Interval containment helper `Ioo a b ⊆ Ioo c d` from `c ≤ a` and `b ≤ d`. -/
theorem Ioo_sub_of_le {a b c d : ℝ} (hac : c ≤ a) (hbd : b ≤ d) : Ioo a b ⊆ Ioo c d :=
  fun _ hx ↦ ⟨lt_of_le_of_lt hac hx.1, lt_of_lt_of_le hx.2 hbd⟩

/-- Geometric inclusion of `(ℓ-1)ε .. (ℓ+2)ε` across adjacent continuum cells at
`p ∈ interiorContNodes M`. -/
theorem interior_cont_geom {N : ℕ} (M : QCMesh N) {p : Fin M.K}
    (hp : p ∈ interiorContNodes M) :
    let ℓ := nodeAtomIndex M p.succ; let p1 := qcNextElem M p; let m1 := qcNextShift M p
    M.isContinuumElem p ∧ M.isContinuumElem p1 ∧
    M.nodes p.castSucc ≤ ((ℓ - 1 : ℤ) : ℝ) * atomSpacing N ∧
    ((ℓ + 2 : ℤ) : ℝ) * atomSpacing N ≤ M.nodes p1.succ + (m1 : ℝ) ∧
    M.nodes p.succ = M.nodes p1.castSucc + (m1 : ℝ) := by
  have hp_i := (isInteriorContNode_def M p).mp ((mem_interiorContNodes_iff M p).mp hp)
  have hε := atomSpacing_pos M.hN; have hθ := nodeAtomFrac_mem_Ico M p.succ
  have hx := nodes_eq_nodeAtomIndex_add_nodeAtomFrac M p.succ
  have hlenL := cont_node_cell_bounds M hp_i.1; have hlenR := cont_node_cell_bounds M hp_i.2
  have hL0 : M.nodes p.castSucc ≤ ((nodeAtomIndex M p.succ - 1 : ℤ) : ℝ) * atomSpacing N := by
    have := mul_lt_mul_of_pos_right hθ.2 hε; push_cast; linarith
  have hR2 : ((nodeAtomIndex M p.succ + 2 : ℤ) : ℝ) * atomSpacing N ≤
      M.nodes (qcNextElem M p).succ + (qcNextShift M p : ℝ) := by
    have h0 := mul_nonneg hθ.1 hε.le
    linarith [nodes_qcNextElem_castSucc M p, nodes_qcNextElem_succ M p,
      show ((nodeAtomIndex M p.succ + 2 : ℤ) : ℝ) * atomSpacing N =
        (nodeAtomIndex M p.succ : ℝ) * atomSpacing N + 2 * atomSpacing N by push_cast; ring]
  exact ⟨hp_i.1, hp_i.2, hL0, hR2, (nodes_qcNextElem_castSucc M p).symm⟩

/-- Exact crossing-bond difference quotient and QC energy formulas across an interior continuum node
`p ∈ interiorContNodes M` (`s = 0, 1, 2`, Case 1 of Appendix A, lines 2076–2176). -/
theorem interiorContNode_crossing_split {N : ℕ} (M : QCMesh N) (φ : ℝ → ℝ) {F : ℝ} {y_h : ℝ → ℝ}
    (hy : IsQCDeform M F y_h) {p : Fin M.K} (hp : p ∈ interiorContNodes M) :
    let θ := nodeAtomFrac M p.succ; let ε := atomSpacing N
    let yL := qcElemSlope M y_h p; let yR := qcElemSlope M y_h (qcNextElem M p)
    let b0 := crossingBond M p 0; let b1 := crossingBond M p 1; let b2 := crossingBond M p 2
    ((1 : ℝ) * bondDiffQuot b0 y_h = (1 - θ) * yR + θ * yL ∧
     qcAtomBondEnergy M φ y_h b0 = 0 ∧
     qcContBondEnergy M φ y_h b0 = ε * (θ * φ yL + (1 - θ) * φ yR)) ∧
    ((2 : ℝ) * bondDiffQuot b1 y_h = (1 - θ) * yR + (1 + θ) * yL ∧
     qcAtomBondEnergy M φ y_h b1 = 0 ∧
     qcContBondEnergy M φ y_h b1 = (ε / 2) * ((1 + θ) * φ (2 * yL) + (1 - θ) * φ (2 * yR))) ∧
    ((2 : ℝ) * bondDiffQuot b2 y_h = (2 - θ) * yR + θ * yL ∧
     qcAtomBondEnergy M φ y_h b2 = 0 ∧
     qcContBondEnergy M φ y_h b2 = (ε / 2) * (θ * φ (2 * yL) + (2 - θ) * φ (2 * yR))) := by
  intro θ ε yL yR b0 b1 b2
  let ℓ := nodeAtomIndex M p.succ; let x := M.nodes p.succ
  let p1 := qcNextElem M p; let m1 := qcNextShift M p
  have hε := atomSpacing_pos M.hN; have hθ := nodeAtomFrac_mem_Ico M p.succ
  have hx := nodes_eq_nodeAtomIndex_add_nodeAtomFrac M p.succ
  obtain ⟨hcL, hcR, hL0, hR2, hx_p1⟩ := interior_cont_geom M hp
  have hx0 : x - (ℓ : ℝ) * ε = θ * ε := by dsimp [x, ε]; rw [hx]; ring
  have h1x : ((ℓ + 1 : ℤ) : ℝ) * ε - x = (1 - θ) * ε := by dsimp [x, ε]; rw [hx]; push_cast; ring
  have hx_m1 : x - ((ℓ - 1 : ℤ) : ℝ) * ε = (1 + θ) * ε := by
    dsimp [x, ε]; rw [hx]; push_cast; ring
  have h2x : ((ℓ + 2 : ℤ) : ℝ) * ε - x = (2 - θ) * ε := by dsimp [x, ε]; rw [hx]; push_cast; ring
  have hI_L : ∀ a : ℤ, ((ℓ - 1 : ℤ) : ℝ) * ε ≤ (a : ℝ) * ε →
      Ioo ((a : ℝ) * ε) x ⊆
        Ioo (M.nodes p.castSucc + ((0 : ℤ) : ℝ)) (M.nodes p.succ + ((0 : ℤ) : ℝ)) :=
    fun a ha ↦ Ioo_sub_of_le (by simp; linarith [hL0, ha]) (by simp [x])
  have hI_R : ∀ c : ℤ, (c : ℝ) * ε ≤ ((ℓ + 2 : ℤ) : ℝ) * ε →
      Ioo x ((c : ℝ) * ε) ⊆ Ioo (M.nodes p1.castSucc + (m1 : ℝ)) (M.nodes p1.succ + (m1 : ℝ)) :=
    fun c hc ↦ Ioo_sub_of_le hx_p1.symm.le (le_trans hc hR2)
  have hdy : ∀ A B : ℝ, Ioo A x ⊆
        Ioo (M.nodes p.castSucc + ((0 : ℤ) : ℝ)) (M.nodes p.succ + ((0 : ℤ) : ℝ)) →
      Ioo x B ⊆ Ioo (M.nodes p1.castSucc + (m1 : ℝ)) (M.nodes p1.succ + (m1 : ℝ)) →
      A ≤ x → x ≤ B → (y_h B - y_h A) / ε = ((B - x) * yR + (x - A) * yL) / ε :=
    fun A B hA hB hAx hxB ↦ by
      have hp_lt := M.strictMono (Fin.castSucc_lt_succ (i := p))
      have hp1_lt := M.strictMono (Fin.castSucc_lt_succ (i := p1))
      have hA_lo : M.nodes p.castSucc + ((0 : ℤ) : ℝ) ≤ A := by
        rcases eq_or_lt_of_le hAx with rfl | hlt
        · simp only [Int.cast_zero, add_zero]; exact hp_lt.le
        · exact (endpoints_le_of_Ioo_subset hlt hA).1
      have hB_hi : B ≤ M.nodes p1.succ + (m1 : ℝ) := by
        rcases eq_or_lt_of_le hxB with rfl | hlt
        · linarith [hx_p1]
        · exact (endpoints_le_of_Ioo_subset hlt hB).2
      have hx_in0 :
          x ∈ Icc (M.nodes p.castSucc + ((0 : ℤ) : ℝ)) (M.nodes p.succ + ((0 : ℤ) : ℝ)) :=
        ⟨by simp only [Int.cast_zero, add_zero]; exact hp_lt.le, by simp [x]⟩
      have hx_in1 : x ∈ Icc (M.nodes p1.castSucc + (m1 : ℝ)) (M.nodes p1.succ + (m1 : ℝ)) :=
        ⟨hx_p1.symm.le, by linarith [hx_p1]⟩
      have h1 := qcDeform_sub_eq_of_mem_Icc M hy 0 p (A := A) (B := x)
        ⟨hA_lo, by simpa [x] using hAx⟩ hx_in0
      have h2 := qcDeform_sub_eq_of_mem_Icc M hy m1 p1 (A := x) (B := B)
        hx_in1 ⟨by linarith [hx_p1, hxB], hB_hi⟩
      dsimp only [yL, yR]
      rw [show y_h B - y_h A = (y_h B - y_h x) + (y_h x - y_h A) by ring, h1, h2]
  have hr0 : (modAtomBond N M.hN ℓ false).range = 1 := by simp
  have hr1 : (modAtomBond N M.hN (ℓ - 1) true).range = 2 := by simp
  have hr2 : (modAtomBond N M.hN ℓ true).range = 2 := by simp
  have hB0 : ((ℓ + ((modAtomBond N M.hN ℓ false).range : ℤ) : ℤ) : ℝ) * ε =
      ((ℓ + 1 : ℤ) : ℝ) * ε := by rw [hr0]; push_cast; ring
  have hB1 : ((ℓ - 1 + ((modAtomBond N M.hN (ℓ - 1) true).range : ℤ) : ℤ) : ℝ) * ε =
      ((ℓ + 1 : ℤ) : ℝ) * ε := by rw [hr1]; push_cast; ring
  have hB2 : ((ℓ + ((modAtomBond N M.hN ℓ true).range : ℤ) : ℤ) : ℝ) * ε =
      ((ℓ + 2 : ℤ) : ℝ) * ε := by rw [hr2]; push_cast; ring
  have hx_ge0 : (ℓ : ℝ) * ε ≤ x := by linarith [mul_nonneg hθ.1 hε.le, hx0]
  have hx_ge_m1 : ((ℓ - 1 : ℤ) : ℝ) * ε ≤ x := by
    linarith [mul_nonneg (by linarith [hθ.1] : 0 ≤ 1 + θ) hε.le, hx_m1]
  have hx_le1 : x ≤ ((ℓ + 1 : ℤ) : ℝ) * ε := by
    linarith [mul_nonneg (sub_nonneg.mpr hθ.2.le) hε.le, h1x]
  have hx_le2 : x ≤ ((ℓ + 2 : ℤ) : ℝ) * ε := by
    linarith [mul_nonneg (by linarith [hθ.2] : 0 ≤ 2 - θ) hε.le, h2x]
  have hL_0 := hI_L ℓ (mul_le_mul_of_nonneg_right (by push_cast; linarith) hε.le)
  have hL_m1 := hI_L (ℓ - 1) le_rfl
  have hR_1 := hI_R (ℓ + 1) (mul_le_mul_of_nonneg_right (by push_cast; linarith) hε.le)
  have hR_2 := hI_R (ℓ + 2) le_rfl
  have hs0 := modAtomBond_energy_split M φ hy ℓ false hx_ge0 le_rfl (hB0 ▸ hx_le1)
    0 hcL hL_0 m1 hcR (hB0 ▸ hR_1) (by simp)
  have hs1 := modAtomBond_energy_split M φ hy (ℓ - 1) true hx_ge_m1 le_rfl (hB1 ▸ hx_le1)
    0 hcL hL_m1 m1 hcR (hB1 ▸ hR_1) (by simp)
  have hs2 := modAtomBond_energy_split M φ hy ℓ true hx_ge0 le_rfl (hB2 ▸ hx_le2)
    0 hcL hL_0 m1 hcR (hB2 ▸ hR_2) (by simp)
  have hε_ne : ε ≠ 0 := hε.ne'
  have hdy0 : (y_h (((ℓ + 1 : ℤ) : ℝ) * ε) - y_h ((ℓ : ℝ) * ε)) / ε =
      (1 - θ) * yR + θ * yL := by
    rw [hdy _ _ hL_0 hR_1 hx_ge0 hx_le1, h1x, hx0]; field_simp [hε_ne]
  have hdy1 : (y_h (((ℓ + 1 : ℤ) : ℝ) * ε) - y_h (((ℓ - 1 : ℤ) : ℝ) * ε)) / ε =
      (1 - θ) * yR + (1 + θ) * yL := by
    rw [hdy _ _ hL_m1 hR_1 hx_ge_m1 hx_le1, h1x, hx_m1]; field_simp [hε_ne]
  have hdy2 : (y_h (((ℓ + 2 : ℤ) : ℝ) * ε) - y_h ((ℓ : ℝ) * ε)) / ε =
      (2 - θ) * yR + θ * yL := by
    rw [hdy _ _ hL_0 hR_2 hx_ge0 hx_le2, h2x, hx0]; field_simp [hε_ne]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · change (1 : ℝ) * bondDiffQuot (crossingBond M p 0) y_h = (1 - θ) * yR + θ * yL
    rw [crossingBond_zero]; have h := hs0.1
    rw [hB0, hr0, Nat.cast_one] at h; exact h.trans hdy0
  · change qcAtomBondEnergy M φ y_h (crossingBond M p 0) = 0
    rw [crossingBond_zero]; have h := hs0.2.2.1
    rw [h, sub_self, zero_div, zero_mul]
  · change qcContBondEnergy M φ y_h (crossingBond M p 0) = ε * (θ * φ yL + (1 - θ) * φ yR)
    rw [crossingBond_zero]; have h := hs0.2.2.2
    rw [hB0, hr0, Nat.cast_one, one_mul, one_mul, div_one, one_mul, hx0, h1x] at h
    rw [h]; ring
  · change (2 : ℝ) * bondDiffQuot (crossingBond M p 1) y_h = (1 - θ) * yR + (1 + θ) * yL
    rw [crossingBond_one]; have h := hs1.1
    rw [hB1, hr1, Nat.cast_ofNat] at h; exact h.trans hdy1
  · change qcAtomBondEnergy M φ y_h (crossingBond M p 1) = 0
    rw [crossingBond_one]; have h := hs1.2.2.1
    rw [h, sub_self, zero_div, zero_mul]
  · change qcContBondEnergy M φ y_h (crossingBond M p 1) =
      (ε / 2) * ((1 + θ) * φ (2 * yL) + (1 - θ) * φ (2 * yR))
    rw [crossingBond_one]; have h := hs1.2.2.2
    rw [hB1, hr1, Nat.cast_ofNat, hx_m1, h1x] at h; rw [h]; ring
  · change (2 : ℝ) * bondDiffQuot (crossingBond M p 2) y_h = (2 - θ) * yR + θ * yL
    rw [crossingBond_two]; have h := hs2.1
    rw [hB2, hr2, Nat.cast_ofNat] at h; exact h.trans hdy2
  · change qcAtomBondEnergy M φ y_h (crossingBond M p 2) = 0
    rw [crossingBond_two]; have h := hs2.2.2.1
    rw [h, sub_self, zero_div, zero_mul]
  · change qcContBondEnergy M φ y_h (crossingBond M p 2) =
      (ε / 2) * (θ * φ (2 * yL) + (2 - θ) * φ (2 * yR))
    rw [crossingBond_two]; have h := hs2.2.2.2
    rw [hB2, hr2, Nat.cast_ofNat, hx0, h2x] at h; rw [h]; ring

end Papers.arxiv_1112_5480
end
