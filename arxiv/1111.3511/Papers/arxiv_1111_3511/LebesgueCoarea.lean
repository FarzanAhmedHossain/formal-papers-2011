module

public import Papers.arxiv_1111_3511.SupportGeometry
public import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# Lebesgue Coarea Fundamental Domains and Reversed Minkowski for `t`-Convex Polygons

Formalization of Section 5 of François Fillastre,
*Polygons of the Lorentzian plane and spherical simplexes* (`arXiv:1111.3511v3`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **Lorentzian triangle area**: `volume_convexHull_zero_orthLine_segment`.
2. **Coarea sector and fundamental domain**: `coareaSector`, `volume_coareaSector`,
   `volume_coareaSector_inter`, `isFundamentalDomain_coareaSector_inter`,
   `volume_eq_coarea_of_isFundamentalDomain`, `volume_eq_coarea_of_isFundamentalDomain_subset`.
3. **Polygon reversed Minkowski inequality**: `pos_smul_image_tConvexPolygon`,
   `tConvexPolygon_reversed_minkowski`.

## Source correspondence (`polymink3b.tex`, `arXiv:1111.3511v3`)
* Section 5 (`\label{fig:polygonaire}`, 493–568).
-/

public section

open scoped BigOperators Matrix Pointwise Topology

namespace Papers.arxiv_1111_3511

noncomputable section

section GeometricCoarea

private lemma convexHull_stdTriangle_eq :
    convexHull ℝ ({(0 : Fin 2 → ℝ), ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)) =
      {u : Fin 2 → ℝ | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 + u 1 ≤ 1} := by
  refine Set.Subset.antisymm (convexHull_min (by rintro x (rfl | rfl | rfl) <;> simp)
    fun _ hx _ hy _ _ ha hb _ ↦ ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1),
      by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hx.2.2, hy.2.2]⟩)
    fun u hu ↦ ?_
  set s := u 0 + u 1
  rcases eq_or_lt_of_le (add_nonneg hu.1 hu.2.1) with hs0 | hs_pos
  · rw [show u = 0 by ext i; fin_cases i <;> dsimp <;> linarith [hu.1, hu.2.1]]
    exact subset_convexHull ℝ _ (Set.mem_insert _ _)
  let w : Fin 2 → ℝ := (1 - u 0 / s) • ![0, 1] + (u 0 / s) • ![1, 0]
  have hw : w ∈ convexHull ℝ ({(0 : Fin 2 → ℝ), ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)) :=
    segment_subset_convexHull (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (by rw [segment_eq_image]; exact ⟨u 0 / s,
        ⟨div_nonneg hu.1 hs_pos.le, div_le_one_of_le₀ (by linarith [hu.2.1]) hs_pos.le⟩, rfl⟩)
  rw [show u = (1 - s) • (0 : Fin 2 → ℝ) + s • w by
    ext i; fin_cases i
    · change u 0 = (1 - s) * 0 + s * ((1 - u 0 / s) * 0 + (u 0 / s) * 1)
      dsimp only [s]; field_simp [hs_pos.ne']; ring
    · change u 1 = (1 - s) * 0 + s * ((1 - u 0 / s) * 1 + (u 0 / s) * 0)
      dsimp only [s]; field_simp [hs_pos.ne']; ring]
  refine (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (Set.mem_insert _ _)) hw ?_
  rw [segment_eq_image]; exact ⟨s, ⟨hs_pos.le, hu.2.2⟩, rfl⟩

private lemma volume_stdTriangle : MeasureTheory.volume
    (convexHull ℝ ({(0 : Fin 2 → ℝ), ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ))) =
    ENNReal.ofReal (1 / 2 : ℝ) := by
  rw [convexHull_stdTriangle_eq]
  set T : Set (Fin 2 → ℝ) := {u | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 + u 1 ≤ 1}
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u ↦ 1 - u
  have hf_img : f '' T = {u : Fin 2 → ℝ | u 0 ≤ 1 ∧ u 1 ≤ 1 ∧ 1 ≤ u 0 + u 1} := by
    ext u; simp only [Set.mem_image, Set.mem_ofPred_eq, T]
    refine ⟨?_, fun _ ↦ ⟨1 - u, ⟨by simp only [Pi.sub_apply, Pi.one_apply]; linarith,
      by simp only [Pi.sub_apply, Pi.one_apply]; linarith,
      by simp only [Pi.sub_apply, Pi.one_apply]; linarith⟩,
      by ext i; fin_cases i <;> simp [f]⟩⟩
    rintro ⟨v, hv, rfl⟩; simp only [f, Pi.sub_apply, Pi.one_apply]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hf_vol : MeasureTheory.volume (f '' T) = MeasureTheory.volume T := by
    rw [show f '' T = (fun u : Fin 2 → ℝ ↦ (-1 : Fin 2 → ℝ) + u) ⁻¹'
        (((-1 : ℝ) • (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))) '' T) by
      ext u; simp only [Set.mem_image, Set.mem_preimage, LinearMap.smul_apply, LinearMap.id_apply]
      exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨v, hv, by rw [← h]; ext i; simp [f]; ring⟩,
        fun ⟨v, hv, h⟩ ↦ ⟨v, hv, by ext i; have := congrFun h i; simp [f] at *; linarith⟩⟩,
      MeasureTheory.measure_preimage_add, MeasureTheory.Measure.addHaar_image_linearMap,
      LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun]; norm_num
  have hQ_eq : Set.Icc (0 : Fin 2 → ℝ) 1 = T ∪ f '' T := by
    rw [hf_img]; ext u; simp only [T, Set.mem_Icc, Set.mem_union, Set.mem_ofPred_eq, Pi.le_def,
      Pi.zero_apply, Pi.one_apply, Fin.forall_fin_two]
    exact ⟨fun ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ ↦ (le_total (u 0 + u 1) 1).imp
      (fun h ↦ ⟨h0, h1, h⟩) (fun h ↦ ⟨h2, h3, h⟩), fun h ↦ h.elim
      (fun ⟨_, _, _⟩ ↦ ⟨⟨‹_›, ‹_›⟩, ⟨by linarith, by linarith⟩⟩)
      fun ⟨_, _, _⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨‹_›, ‹_›⟩⟩⟩
  have hline_vol : MeasureTheory.volume {u : Fin 2 → ℝ | u 0 + u 1 = 1} = 0 := by
    let H : AffineSubspace ℝ (Fin 2 → ℝ) :=
      AffineSubspace.mk' ![1, 0] (LinearMap.ker (lorentzBilin ![1, -1]))
    have hH : (H : Set (Fin 2 → ℝ)) = {u : Fin 2 → ℝ | u 0 + u 1 = 1} := by
      ext u; simp only [H, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
        LinearMap.mem_ker, lorentzBilin_apply, Pi.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Set.mem_ofPred_eq]; exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
    rw [← hH]; refine MeasureTheory.Measure.addHaar_affineSubspace _ H fun ht ↦ ?_
    have h0 : (0 : Fin 2 → ℝ) ∈ (H : Set _) := ht ▸ Set.mem_univ _; rw [hH] at h0; norm_num at h0
  have hfT : IsClosed (f '' T) := by
    rw [hf_img]; exact (isClosed_le (continuous_apply 0) continuous_const).inter
      ((isClosed_le (continuous_apply 1) continuous_const).inter
        (isClosed_le continuous_const ((continuous_apply 0).add (continuous_apply 1))))
  have hadd := MeasureTheory.measure_union_add_inter (μ := MeasureTheory.volume)
    T hfT.measurableSet
  rw [← hQ_eq, show MeasureTheory.volume (Set.Icc (0 : Fin 2 → ℝ) 1) = 1 by
      rw [Real.volume_Icc_pi]; simp,
    MeasureTheory.measure_mono_null (by
      rw [hf_img]; rintro u ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩⟩; exact le_antisymm h1 h2) hline_vol,
    add_zero, hf_vol, ← two_mul] at hadd
  rw [show MeasureTheory.volume T = (2 : ENNReal)⁻¹ by rw [← mul_one (2 : ENNReal)⁻¹, hadd,
    ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul], one_div,
    ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

/-- **Triangle area formula** (`polymink3b.tex`, lines 505–507): for `η ∈ unitHyperbola`,
`0 ≤ h`, and `a ≤ b`, the Lebesgue area of the triangle with vertices `0`,
`h • η + a • rightTangent η`, and `h • η + b • rightTangent η` equals `(1 / 2) * (b - a) * h`. -/
theorem volume_convexHull_zero_orthLine_segment {η : Fin 2 → ℝ} (hη : η ∈ unitHyperbola)
    {h a b : ℝ} (hh : 0 ≤ h) (hab : a ≤ b) : MeasureTheory.volume (convexHull ℝ
      ({0, h • η + a • rightTangent η, h • η + b • rightTangent η} : Set (Fin 2 → ℝ))) =
    ENNReal.ofReal ((1 / 2 : ℝ) * (b - a) * h) := by
  obtain ⟨θ, rfl⟩ := exists_rapidityVec_of_mem_unitHyperbola hη
  have hpt (c : ℝ) : (hypTransMatrix θ).mulVec ![c, h] =
      h • rapidityVec θ + c • rightTangent (rapidityVec θ) := by
    ext i; fin_cases i <;> simp [rapidityVec_zero_apply, rapidityVec_one_apply,
      rightTangent_zero_apply, rightTangent_one_apply] <;> ring
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin' (Matrix.of ![![a, b], ![h, h]])
  have himg1 : (hypTransMatrix θ).mulVec '' convexHull ℝ
      ({(0 : Fin 2 → ℝ), ![a, h], ![b, h]} : Set (Fin 2 → ℝ)) = convexHull ℝ
      ({0, h • rapidityVec θ + a • rightTangent (rapidityVec θ),
        h • rapidityVec θ + b • rightTangent (rapidityVec θ)} : Set (Fin 2 → ℝ)) := by
    rw [show (hypTransMatrix θ).mulVec = (Matrix.toLin' (hypTransMatrix θ) : _ → _) from rfl,
      LinearMap.image_convexHull]
    simp only [Set.image_insert_eq, Set.image_singleton, Matrix.toLin'_apply, Matrix.mulVec_zero,
      hpt a, hpt b]
  have himg2 : L '' convexHull ℝ ({(0 : Fin 2 → ℝ), ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)) =
      convexHull ℝ ({(0 : Fin 2 → ℝ), ![a, h], ![b, h]} : Set (Fin 2 → ℝ)) := by
    rw [LinearMap.image_convexHull]
    simp only [Set.image_insert_eq, Set.image_singleton, map_zero,
      show L ![1, 0] = ![a, h] by ext i; fin_cases i <;> simp [L],
      show L ![0, 1] = ![b, h] by ext i; fin_cases i <;> simp [L]]
  rw [← himg1, volume_image_hypTransMatrix, ← himg2,
    MeasureTheory.Measure.addHaar_image_linearMap,
    show LinearMap.det L = -(b - a) * h by
      rw [show LinearMap.det L = (Matrix.of ![![a, b], ![h, h]]).det by
        rw [← LinearMap.det_toMatrix']; simp [L], Matrix.det_fin_two]; simp; ring,
    volume_stdTriangle, abs_of_nonpos (by nlinarith), ← ENNReal.ofReal_mul (by nlinarith)]
  congr 1; ring

private def coareaTriangle {n : ℕ} (η : Fin 2 → ℝ) (φ h : Fin n → ℝ) (i : Fin n) :
    Set (Fin 2 → ℝ) := convexHull ℝ ({(0 : Fin 2 → ℝ),
  leftEdgeVertex (fundamentalNormals η φ i) (φ (cyclicPrev i)) (h (cyclicPrev i)) (h i),
  edgeVertex (fundamentalNormals η φ i) (φ i) (h i) (h (cyclicNext i))} : Set (Fin 2 → ℝ))

/-- Sector spanned from the origin by the `n` fundamental edges of
`tConvexPolygon t (fundamentalNormals η φ) h`. -/
def coareaSector {n : ℕ} (η : Fin 2 → ℝ) (φ h : Fin n → ℝ) : Set (Fin 2 → ℝ) :=
  ⋃ i : Fin n, coareaTriangle η φ h i

/-- Definitional unfolding of `coareaSector`. -/
theorem coareaSector_def {n : ℕ} (η : Fin 2 → ℝ) (φ h : Fin n → ℝ) : coareaSector η φ h =
    ⋃ i : Fin n, convexHull ℝ ({(0 : Fin 2 → ℝ),
      leftEdgeVertex (fundamentalNormals η φ i) (φ (cyclicPrev i)) (h (cyclicPrev i)) (h i),
      edgeVertex (fundamentalNormals η φ i) (φ i) (h i) (h (cyclicNext i))} :
        Set (Fin 2 → ℝ)) := by rfl

private def rayRapidity (x : Fin 2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((x 1 + x 0) / (x 1 - x 0))

private lemma measurable_rayRapidity : Measurable rayRapidity :=
  (Real.measurable_log.comp (((continuous_apply 1).measurable.add
    (continuous_apply 0).measurable).div ((continuous_apply 1).measurable.sub
      (continuous_apply 0).measurable))).const_mul _

private lemma rayRapidity_hypTransMatrix {s : ℝ} {x : Fin 2 → ℝ} (hx : x ∈ futureCone) :
    rayRapidity ((hypTransMatrix s).mulVec x) = rayRapidity x + s := by
  have habs := abs_lt.mp (mem_futureCone_iff_abs_lt.mp hx); dsimp [rayRapidity]
  rw [mulVec_hypTransMatrix_zero, mulVec_hypTransMatrix_one,
    show (Real.sinh s * x 0 + Real.cosh s * x 1) + (Real.cosh s * x 0 + Real.sinh s * x 1) =
      Real.exp s * (x 1 + x 0) by rw [← Real.cosh_add_sinh s]; ring,
    show (Real.sinh s * x 0 + Real.cosh s * x 1) - (Real.cosh s * x 0 + Real.sinh s * x 1) =
      Real.exp (-s) * (x 1 - x 0) by rw [← Real.cosh_sub_sinh s]; ring,
    show Real.exp s * (x 1 + x 0) / (Real.exp (-s) * (x 1 - x 0)) =
      Real.exp (2 * s) * ((x 1 + x 0) / (x 1 - x 0)) by
        rw [Real.exp_neg, show (2 : ℝ) * s = s + s by ring, Real.exp_add]; field_simp,
    Real.log_mul (Real.exp_pos _).ne' (div_pos (by linarith) (by linarith)).ne', Real.log_exp]
  ring

private lemma rayRapidity_le_iff {u v : Fin 2 → ℝ} (hu : u ∈ futureCone) (hv : v ∈ futureCone) :
    rayRapidity u ≤ rayRapidity v ↔ u 0 * v 1 ≤ u 1 * v 0 := by
  have hau := abs_lt.mp (mem_futureCone_iff_abs_lt.mp hu)
  have hav := abs_lt.mp (mem_futureCone_iff_abs_lt.mp hv); dsimp [rayRapidity]
  rw [mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 1 / 2), Real.log_le_log_iff
    (div_pos (by linarith) (by linarith)) (div_pos (by linarith) (by linarith)),
    div_le_div_iff₀ (by linarith) (by linarith)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma eq_smul_rapidityVec_of_rayRapidity {x : Fin 2 → ℝ} (hx : x ∈ futureCone) :
    ∃ r : ℝ, 0 < r ∧ x = r • rapidityVec (rayRapidity x) := by
  set r := Real.sqrt (-lorentzInner x x)
  have hr : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr (mem_futureCone_iff.mp hx).1)
  obtain ⟨θ, hθ⟩ := exists_rapidityVec_of_mem_unitHyperbola (unitNormalize_mem_unitHyperbola hx)
  have hnx : x = r • rapidityVec θ := by rw [← hθ, unitNormalize_def, smul_inv_smul₀ hr.ne']
  refine ⟨r, hr, ?_⟩
  rwa [show rayRapidity x = θ by
    rw [hnx]; dsimp [rayRapidity]; simp only [rapidityVec_zero_apply, rapidityVec_one_apply]
    rw [show (r * Real.cosh θ + r * Real.sinh θ) / (r * Real.cosh θ - r * Real.sinh θ) =
        (Real.cosh θ + Real.sinh θ) / (Real.cosh θ - Real.sinh θ) by field_simp [hr.ne'],
      Real.cosh_add_sinh, Real.cosh_sub_sinh, ← Real.exp_sub, sub_neg_eq_add, Real.log_exp]; ring]

private lemma boost_lincomb (θ h τ : ℝ) :
    (hypTransMatrix (-θ)).mulVec (h • rapidityVec θ + τ • rightTangent (rapidityVec θ)) =
      ![τ, h] := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    hypTransMatrix_mulVec_rightTangent, hypTransMatrix_mulVec_rapidityVec, add_neg_cancel]
  ext i; fin_cases i <;> simp [rapidityVec_zero_apply, rapidityVec_one_apply,
    rightTangent_zero_apply, rightTangent_one_apply]

private lemma boost_leftEdgeVertex (θ φ_prev h₀ h₁ : ℝ) :
    (hypTransMatrix (-θ)).mulVec (leftEdgeVertex (rapidityVec θ) φ_prev h₀ h₁) =
      ![-leftSignedDist (rapidityVec θ) φ_prev h₀ h₁, h₁] :=
  leftEdgeVertex_eq_signedDist (rapidityVec_mem_unitHyperbola θ) _ _ _ ▸ boost_lincomb ..

private lemma boost_edgeVertex (θ φ h₁ h₂ : ℝ) :
    (hypTransMatrix (-θ)).mulVec (edgeVertex (rapidityVec θ) φ h₁ h₂) =
      ![rightSignedDist (rapidityVec θ) φ h₁ h₂, h₁] :=
  edgeVertex_eq_signedDist (rapidityVec_mem_unitHyperbola θ) _ _ _ ▸ boost_lincomb ..

private lemma mem_triangle_mem_futureCone_and_rayRapidity {η : Fin 2 → ℝ} (hη : η ∈ unitHyperbola)
    {φ_prev φ h₀ h₁ h₂ : ℝ} (hh₁ : 0 < h₁)
    (hlen : 0 ≤ (h₁ * Real.cosh φ_prev - h₀) / Real.sinh φ_prev +
      (h₁ * Real.cosh φ - h₂) / Real.sinh φ)
    (hvLf : leftEdgeVertex η φ_prev h₀ h₁ ∈ futureCone)
    (hvRf : edgeVertex η φ h₁ h₂ ∈ futureCone) {x : Fin 2 → ℝ}
    (hx : x ∈ convexHull ℝ ({0, leftEdgeVertex η φ_prev h₀ h₁,
      edgeVertex η φ h₁ h₂} : Set (Fin 2 → ℝ))) :
    (x = 0 ∨ (x ∈ futureCone ∧ rayRapidity x ∈ Set.Icc
      (rayRapidity (leftEdgeVertex η φ_prev h₀ h₁)) (rayRapidity (edgeVertex η φ h₁ h₂)))) ∧
      -lorentzInner x η ≤ h₁ := by
  obtain ⟨θ, rfl⟩ := exists_rapidityVec_of_mem_unitHyperbola hη
  set l := leftSignedDist (rapidityVec θ) φ_prev h₀ h₁
  set r := rightSignedDist (rapidityVec θ) φ h₁ h₂
  let K : Set (Fin 2 → ℝ) := {y | 0 ≤ y 1 ∧ y 1 ≤ h₁ ∧ (-l) * y 1 ≤ h₁ * y 0 ∧ h₁ * y 0 ≤ r * y 1}
  have hsub_K : (hypTransMatrix (-θ)).mulVec '' convexHull ℝ
      ({0, leftEdgeVertex (rapidityVec θ) φ_prev h₀ h₁,
        edgeVertex (rapidityVec θ) φ h₁ h₂} : Set (Fin 2 → ℝ)) ⊆ K := by
    rw [show (hypTransMatrix (-θ)).mulVec = (Matrix.toLin' (hypTransMatrix (-θ)) : _ → _) from
        rfl, LinearMap.image_convexHull]
    refine convexHull_min ?_ fun _ ha _ hb _ _ hu hv _ ↦ ?_
    · simp only [Set.image_insert_eq, Set.image_singleton, Matrix.toLin'_apply,
        Matrix.mulVec_zero, boost_leftEdgeVertex, boost_edgeVertex]
      have hle := signedDist_neg_le (rapidityVec_mem_unitHyperbola θ) hlen
      rintro y (rfl | rfl | rfl) <;> [simp [K, hh₁.le];
        exact ⟨hh₁.le, le_rfl, le_of_eq (by simp; ring), by simp; nlinarith⟩;
        exact ⟨hh₁.le, le_rfl, by simp; nlinarith, le_of_eq (by simp; ring)⟩]
    · simp only [K, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hb ⊢
      exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  obtain ⟨hy1_nn, hy1_le, hlo, hhi⟩ := hsub_K ⟨x, hx, rfl⟩
  have hinner_le : -lorentzInner x (rapidityVec θ) ≤ h₁ := by
    have hl1 := lorentzInner_hypTransMatrix (-θ) x (rapidityVec θ)
    rw [hypTransMatrix_mulVec_rapidityVec, add_neg_cancel, lorentzInner_apply,
      rapidityVec_zero_apply, rapidityVec_one_apply, Real.sinh_zero, Real.cosh_zero] at hl1
    linarith
  refine ⟨?_, hinner_le⟩
  rcases eq_or_lt_of_le hy1_nn with hy10 | hy1_pos
  · have hy00 : ((hypTransMatrix (-θ)).mulVec x) 0 = 0 := by
      rw [← hy10, mul_zero] at hlo hhi; nlinarith [hh₁]
    have hxz := congrArg (hypTransMatrix θ).mulVec (show (hypTransMatrix (-θ)).mulVec x = 0 by
      ext i; fin_cases i <;> [exact hy00; exact hy10.symm])
    rw [mulVec_hypTransMatrix_cancel_neg, Matrix.mulVec_zero] at hxz; exact Or.inl hxz
  have hvLf' := mem_futureCone_hypTransMatrix (t := -θ) hvLf
  have hvRf' := mem_futureCone_hypTransMatrix (t := -θ) hvRf
  rw [boost_leftEdgeVertex, mem_futureCone_iff_abs_lt] at hvLf'
  rw [boost_edgeVertex, mem_futureCone_iff_abs_lt] at hvRf'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg] at hvLf' hvRf'
  have hy_fut : (hypTransMatrix (-θ)).mulVec x ∈ futureCone := mem_futureCone_iff_abs_lt.mpr
    (abs_lt.mpr ⟨by nlinarith [(abs_lt.mp hvLf').2, hlo, hy1_pos],
      by nlinarith [(abs_lt.mp hvRf').2, hhi, hy1_pos]⟩)
  have hx_fut : x ∈ futureCone := by
    have h1 := mem_futureCone_hypTransMatrix (t := θ) hy_fut
    rwa [mulVec_hypTransMatrix_cancel_neg] at h1
  refine Or.inr ⟨hx_fut, ?_, ?_⟩
  · have h := (rayRapidity_le_iff (mem_futureCone_hypTransMatrix (t := -θ) hvLf) hy_fut).mpr
      (by rw [boost_leftEdgeVertex]; simpa using hlo)
    rw [rayRapidity_hypTransMatrix hvLf, rayRapidity_hypTransMatrix hx_fut] at h; linarith
  · have h := (rayRapidity_le_iff hy_fut (mem_futureCone_hypTransMatrix (t := -θ) hvRf)).mpr
      (by rw [boost_edgeVertex]; simpa [mul_comm] using hhi)
    rw [rayRapidity_hypTransMatrix hvRf, rayRapidity_hypTransMatrix hx_fut] at h; linarith

private lemma coareaTriangle_vertices_mem_polygon {n : ℕ} [NeZero n] {t : ℝ} {η : Fin 2 → ℝ}
    (hη : η ∈ unitHyperbola) {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i) (hsum : ∑ i, φ i = t)
    {h : Fin n → ℝ} (hh_cone : h ∈ closedSupportCone φ) (hh : ∀ i, 0 < h i) (i : Fin n) :
    leftEdgeVertex (fundamentalNormals η φ i) (φ (cyclicPrev i)) (h (cyclicPrev i)) (h i) ∈
        tConvexPolygon t (fundamentalNormals η φ) h ∧
      edgeVertex (fundamentalNormals η φ i) (φ i) (h i) (h (cyclicNext i)) ∈
        tConvexPolygon t (fundamentalNormals η φ) h := by
  have hv1 := leftVertex_eq_polygonVertex η hsum hφ h 0 i
  have hv2 := polygonVertex_def t η φ h 0 i
  rw [Int.cast_zero, zero_mul, hypTransMatrix_zero, Matrix.one_mulVec] at hv1 hv2
  exact ⟨hv1 ▸ polygonVertex_mem_tConvexPolygon hη hφ hsum hh_cone hh _ _,
    hv2 ▸ polygonVertex_mem_tConvexPolygon hη hφ hsum hh_cone hh 0 i⟩

private lemma coareaTriangle_vertices_mem_futureCone {n : ℕ} [NeZero n] {t : ℝ}
    {η : Fin 2 → ℝ} (hη : η ∈ unitHyperbola) {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i)
    (hsum : ∑ i, φ i = t) {h : Fin n → ℝ} (hh_cone : h ∈ closedSupportCone φ)
    (hh : ∀ i, 0 < h i) (i : Fin n) : leftEdgeVertex (fundamentalNormals η φ i)
      (φ (cyclicPrev i)) (h (cyclicPrev i)) (h i) ∈ futureCone ∧
    edgeVertex (fundamentalNormals η φ i) (φ i) (h i) (h (cyclicNext i)) ∈ futureCone := by
  have ht : 0 < t := hsum ▸ Finset.sum_pos (fun j _ ↦ hφ j) ⟨0, Finset.mem_univ 0⟩
  have hv := coareaTriangle_vertices_mem_polygon hη hφ hsum hh_cone hh i
  exact ⟨tConvexPolygon_subset_futureCone ht (fundamentalNormals_mem_unitHyperbola hη φ) hh hv.1,
    tConvexPolygon_subset_futureCone ht (fundamentalNormals_mem_unitHyperbola hη φ) hh hv.2⟩

private lemma rayRapidity_coareaTriangle_le {n : ℕ} [NeZero n] {t : ℝ} {η : Fin 2 → ℝ}
    (hη : η ∈ unitHyperbola) {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i) (hsum : ∑ i, φ i = t)
    {h : Fin n → ℝ} (hh_cone : h ∈ closedSupportCone φ) (hh : ∀ i, 0 < h i) (i : Fin n) :
    rayRapidity (leftEdgeVertex (fundamentalNormals η φ i) (φ (cyclicPrev i))
      (h (cyclicPrev i)) (h i)) ≤
    rayRapidity (edgeVertex (fundamentalNormals η φ i) (φ i) (h i) (h (cyclicNext i))) := by
  obtain ⟨θ, hθ⟩ := exists_rapidityVec_of_mem_unitHyperbola
    (fundamentalNormals_mem_unitHyperbola hη φ i)
  have hv := coareaTriangle_vertices_mem_futureCone hη hφ hsum hh_cone hh i
  have hcmp := (rayRapidity_le_iff (mem_futureCone_hypTransMatrix (t := -θ) hv.1)
    (mem_futureCone_hypTransMatrix (t := -θ) hv.2)).mpr (by
      rw [hθ, boost_leftEdgeVertex, boost_edgeVertex,
        leftSignedDist_eq (rapidityVec_mem_unitHyperbola θ),
        rightSignedDist_eq (rapidityVec_mem_unitHyperbola θ)]
      have := mem_closedSupportCone_iff.mp hh_cone i; rw [formalEdgeLength_def] at this
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [hh i])
  rw [rayRapidity_hypTransMatrix hv.1, rayRapidity_hypTransMatrix hv.2] at hcmp; linarith

private lemma rayRapidity_coareaTriangle_step {n : ℕ} [NeZero n] {t : ℝ} (η : Fin 2 → ℝ)
    {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i) (hsum : ∑ i, φ i = t) (h : Fin n → ℝ)
    {i : Fin n} (hi : (i : ℕ) + 1 < n) :
    rayRapidity (edgeVertex (fundamentalNormals η φ i) (φ i) (h i) (h (cyclicNext i))) =
      rayRapidity (leftEdgeVertex (fundamentalNormals η φ (cyclicNext i))
        (φ (cyclicPrev (cyclicNext i))) (h (cyclicPrev (cyclicNext i))) (h (cyclicNext i))) := by
  have hne : cyclicNext i ≠ 0 := by
    rw [cyclicNext_eq_succ_of_lt hi]; intro heq; exact absurd (congrArg Fin.val heq) (by simp)
  have hv := leftVertex_eq_polygonVertex η hsum hφ h 0 (cyclicNext i)
  rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne, Int.cast_zero, zero_mul, hypTransMatrix_zero,
    Matrix.one_mulVec, cyclicPrev_cyclicNext, polygonVertex_def, Int.cast_zero, zero_mul,
    hypTransMatrix_zero, Matrix.one_mulVec] at hv; rw [cyclicPrev_cyclicNext, hv]

private lemma rayRapidity_coareaTriangle_last {n : ℕ} [NeZero n] {t : ℝ} {η : Fin 2 → ℝ}
    (hη : η ∈ unitHyperbola) {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i) (hsum : ∑ i, φ i = t)
    {h : Fin n → ℝ} (hh_cone : h ∈ closedSupportCone φ) (hh : ∀ i, 0 < h i)
    {i : Fin n} (hi : (i : ℕ) + 1 = n) :
    rayRapidity (edgeVertex (fundamentalNormals η φ i) (φ i) (h i) (h (cyclicNext i))) =
      rayRapidity (leftEdgeVertex (fundamentalNormals η φ 0) (φ (cyclicPrev 0))
        (h (cyclicPrev 0)) (h 0)) + t := by
  have hv0 := leftVertex_eq_polygonVertex η hsum hφ h 1 0
  rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne, sub_self, polygonVertex_def, Int.cast_zero,
    zero_mul, hypTransMatrix_zero, Matrix.one_mulVec, Int.cast_one, one_mul] at hv0
  rw [← cyclicPrev_eq_iff_eq_cyclicNext.mpr (cyclicNext_eq_zero_of_eq hi).symm, ← hv0,
    rayRapidity_hypTransMatrix (coareaTriangle_vertices_mem_futureCone hη hφ hsum hh_cone hh 0).1]

private lemma rayRapidity_coareaTriangle_lt {n : ℕ} [NeZero n] {t : ℝ} {η : Fin 2 → ℝ}
    (hη : η ∈ unitHyperbola) {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i) (hsum : ∑ i, φ i = t)
    {h : Fin n → ℝ} (hh_cone : h ∈ closedSupportCone φ) (hh : ∀ i, 0 < h i)
    {i j : Fin n} (hij : i < j) :
    rayRapidity (edgeVertex (fundamentalNormals η φ i) (φ i) (h i) (h (cyclicNext i))) ≤
      rayRapidity (leftEdgeVertex (fundamentalNormals η φ j) (φ (cyclicPrev j))
        (h (cyclicPrev j)) (h j)) := by
  have hall (k : ℕ) (hk : k < n) : ∀ m (hm : m < n), m < k →
      rayRapidity (edgeVertex (fundamentalNormals η φ ⟨m, hm⟩) (φ ⟨m, hm⟩) (h ⟨m, hm⟩)
        (h (cyclicNext ⟨m, hm⟩))) ≤ rayRapidity (leftEdgeVertex (fundamentalNormals η φ ⟨k, hk⟩)
          (φ (cyclicPrev ⟨k, hk⟩)) (h (cyclicPrev ⟨k, hk⟩)) (h ⟨k, hk⟩)) := by
    induction k with
    | zero => exact fun _ _ hlt ↦ absurd hlt (Nat.not_lt_zero _)
    | succ k ih =>
      intro m hm hlt; have hk0 : k < n := Nat.lt_of_succ_lt hk
      have hs := rayRapidity_coareaTriangle_step η hφ hsum h (i := ⟨k, hk0⟩) hk
      rw [cyclicNext_eq_succ_of_lt hk] at hs
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hmk | rfl
      · have hle := rayRapidity_coareaTriangle_le hη hφ hsum hh_cone hh ⟨k, hk0⟩
        rw [cyclicNext_eq_succ_of_lt hk] at hle; exact (ih hk0 m hm hmk).trans (hle.trans_eq hs)
      · rw [cyclicNext_eq_succ_of_lt hk]; exact hs.le
  exact hall j.1 j.2 i.1 i.2 hij

private lemma mem_triangle_of_mem_futureCone_sdiff {t : ℝ} {n : ℕ} [NeZero n]
    {η : Fin 2 → ℝ} (hη : η ∈ unitHyperbola) {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i)
    (hsum : ∑ i, φ i = t) {h : Fin n → ℝ} (hh_cone : h ∈ closedSupportCone φ)
    (hh : ∀ i, 0 < h i) (i : Fin n) {x : Fin 2 → ℝ}
    (hx : x ∈ futureCone \ tConvexPolygon t (fundamentalNormals η φ) h)
    (hrap : rayRapidity x ∈ Set.Icc (rayRapidity (leftEdgeVertex (fundamentalNormals η φ i)
        (φ (cyclicPrev i)) (h (cyclicPrev i)) (h i)))
      (rayRapidity (edgeVertex (fundamentalNormals η φ i) (φ i) (h i) (h (cyclicNext i))))) :
    x ∈ coareaTriangle η φ h i := by
  obtain ⟨θ, hθ⟩ := exists_rapidityVec_of_mem_unitHyperbola
    (fundamentalNormals_mem_unitHyperbola hη φ i)
  set vL := leftEdgeVertex (fundamentalNormals η φ i) (φ (cyclicPrev i)) (h (cyclicPrev i)) (h i)
  set vR := edgeVertex (fundamentalNormals η φ i) (φ i) (h i) (h (cyclicNext i))
  have hv := coareaTriangle_vertices_mem_futureCone hη hφ hsum hh_cone hh i
  have hvP := coareaTriangle_vertices_mem_polygon hη hφ hsum hh_cone hh i
  set y := (hypTransMatrix (-θ)).mulVec x
  have hy_fut : y ∈ futureCone := mem_futureCone_hypTransMatrix hx.1
  set l := leftSignedDist (rapidityVec θ) (φ (cyclicPrev i)) (h (cyclicPrev i)) (h i)
  set r := rightSignedDist (rapidityVec θ) (φ i) (h i) (h (cyclicNext i))
  have hlo : (-l) * y 1 ≤ h i * y 0 := by
    have hc := (rayRapidity_le_iff (mem_futureCone_hypTransMatrix (t := -θ) hv.1) hy_fut).mp (by
      rw [rayRapidity_hypTransMatrix hv.1, rayRapidity_hypTransMatrix hx.1]; linarith [hrap.1])
    rw [show (hypTransMatrix (-θ)).mulVec vL = ![-l, h i] by
      dsimp [vL]; rw [hθ, boost_leftEdgeVertex]] at hc; simpa using hc
  have hhi : h i * y 0 ≤ r * y 1 := by
    have hc := (rayRapidity_le_iff hy_fut (mem_futureCone_hypTransMatrix (t := -θ) hv.2)).mp (by
      rw [rayRapidity_hypTransMatrix hx.1, rayRapidity_hypTransMatrix hv.2]; linarith [hrap.2])
    rw [show (hypTransMatrix (-θ)).mulVec vR = ![r, h i] by
      dsimp [vR]; rw [hθ, boost_edgeVertex]] at hc; simpa [mul_comm] using hc
  have hy1_pos : 0 < y 1 := (mem_futureCone_iff.mp hy_fut).2
  let s : ℝ := y 1 / h i; have hs_pos : 0 < s := div_pos hy1_pos (hh i)
  have hp_eq : s⁻¹ • x = h i • rapidityVec θ + (y 0 / s) • rightTangent (rapidityVec θ) := by
    have h1 := congrArg (hypTransMatrix θ).mulVec (show (hypTransMatrix (-θ)).mulVec (s⁻¹ • x) =
        (hypTransMatrix (-θ)).mulVec (h i • rapidityVec θ +
          (y 0 / s) • rightTangent (rapidityVec θ)) by
      rw [boost_lincomb, Matrix.mulVec_smul]; ext j; fin_cases j <;>
        [simp [y, smul_eq_mul, div_eq_inv_mul];
          (simp only [Pi.smul_apply, smul_eq_mul]; change s⁻¹ * y 1 = h i
           dsimp [s]; field_simp [(hh i).ne', hy1_pos.ne'])])
    rwa [mulVec_hypTransMatrix_cancel_neg, mulVec_hypTransMatrix_cancel_neg] at h1
  have hp_seg : s⁻¹ • x ∈ segment ℝ vL vR := by
    rw [show vL = leftEdgeVertex (rapidityVec θ) (φ (cyclicPrev i)) (h (cyclicPrev i)) (h i) by
        dsimp [vL]; rw [hθ],
      show vR = edgeVertex (rapidityVec θ) (φ i) (h i) (h (cyclicNext i)) by dsimp [vR]; rw [hθ],
      segment_eq_image_rightTangent (rapidityVec_mem_unitHyperbola θ)
        (by simpa [formalEdgeLength_def] using mem_closedSupportCone_iff.mp hh_cone i)]
    refine ⟨y 0 / s, ⟨?_, ?_⟩, hp_eq.symm⟩
    · rw [le_div_iff₀ hs_pos]; dsimp [s]; rw [← mul_div_assoc, div_le_iff₀ (hh i)]; linarith
    · rw [div_le_iff₀ hs_pos]; dsimp [s]; rw [← mul_div_assoc, le_div_iff₀ (hh i)]; linarith
  have hp_memP := (convex_tConvexPolygon _ _ _).segment_subset hvP.1 hvP.2 hp_seg
  have hs_lt_one : s < 1 := by
    by_contra! hs_ge; apply hx.2
    rw [show x = s • (s⁻¹ • x) by rw [smul_inv_smul₀ hs_pos.ne'], mem_tConvexPolygon_iff]
    intro j; rw [mem_elemTConvexPolygon_iff]; intro k
    have hpjk := mem_elemTConvexPolygon_iff.mp (mem_tConvexPolygon_iff.mp hp_memP j) k
    rw [Matrix.mulVec_smul, mem_inwardHalfPlane_smul_iff_of_mem_unitHyperbola
      (mem_unitHyperbola_hypTransMatrix (fundamentalNormals_mem_unitHyperbola hη φ j)) (hh j)]
      at hpjk ⊢; rw [lorentzInner_smul_left]; nlinarith [hh j]
  rw [coareaTriangle, show x = (1 - s) • (0 : Fin 2 → ℝ) + s • (s⁻¹ • x) by
    rw [smul_zero, zero_add, smul_inv_smul₀ hs_pos.ne']]
  refine (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (Set.mem_insert _ _))
    (segment_subset_convexHull (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)) hp_seg) ?_
  rw [segment_eq_image]; exact ⟨s, ⟨hs_pos.le, hs_lt_one.le⟩, rfl⟩

private lemma iUnion_Icc_chain {n : ℕ} [NeZero n] {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i)
    (hstep : ∀ i : Fin n, (i : ℕ) + 1 < n → b i = a (cyclicNext i)) (t : ℝ)
    (hlast : ∀ i : Fin n, (i : ℕ) + 1 = n → b i = a 0 + t) :
    (⋃ i : Fin n, Set.Icc (a i) (b i)) = Set.Icc (a 0) (a 0 + t) := by
  have hmono (j k : ℕ) (hj : j < n) (hk : k < n) (hjk : j ≤ k) :
      a ⟨j, hj⟩ ≤ a ⟨k, hk⟩ ∧ b ⟨j, hj⟩ ≤ b ⟨k, hk⟩ := by
    induction k, hjk using Nat.le_induction with
    | base => exact ⟨le_rfl, le_rfl⟩
    | succ k _ ih =>
      have hk0 : k < n := Nat.lt_of_succ_lt hk
      have hs := hstep ⟨k, hk0⟩ hk; rw [cyclicNext_eq_succ_of_lt hk] at hs
      exact ⟨(ih hk0).1.trans ((hab _).trans_eq hs), (ih hk0).2.trans (hs ▸ hab _)⟩
  have hlast_eq : b ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ = a 0 + t :=
    hlast _ (by change n - 1 + 1 = n; have := NeZero.pos n; omega)
  ext θ; simp only [Set.mem_iUnion, Set.mem_Icc]
  refine ⟨fun ⟨i, h1, h2⟩ ↦ ⟨(hmono 0 i.1 (NeZero.pos n) i.2 (Nat.zero_le _)).1.trans h1,
    h2.trans ((hmono i.1 (n - 1) i.2 _ (by have := i.isLt; omega)).2.trans_eq hlast_eq)⟩,
    fun ⟨hθ1, hθ2⟩ ↦ ?_⟩
  have hcov : ∀ m (hm : m < n), θ ≤ b ⟨m, hm⟩ → ∃ i : Fin n, a i ≤ θ ∧ θ ≤ b i := fun m ↦ by
    induction m with
    | zero => exact fun _ h ↦ ⟨0, hθ1, h⟩
    | succ m ih =>
      intro hm hle; by_cases hp : θ ≤ b ⟨m, Nat.lt_of_succ_lt hm⟩; · exact ih _ hp
      have hs := hstep ⟨m, Nat.lt_of_succ_lt hm⟩ hm; rw [cyclicNext_eq_succ_of_lt hm] at hs
      exact ⟨⟨m + 1, hm⟩, by linarith, hle⟩
  exact hcov (n - 1) (Nat.sub_lt (NeZero.pos n) zero_lt_one) (hlast_eq ▸ hθ2)

private lemma rayRapidity_const_measure_zero (θ : ℝ) :
    MeasureTheory.volume {x : Fin 2 → ℝ | x ∈ futureCone ∧ rayRapidity x = θ} = 0 := by
  let S : Submodule ℝ (Fin 2 → ℝ) := ℝ ∙ rapidityVec θ
  refine MeasureTheory.measure_mono_null (fun x ⟨hx, hrx⟩ ↦ ?_)
    (MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume S fun ht ↦ ?_)
  · obtain ⟨r, -, h⟩ := eq_smul_rapidityVec_of_rayRapidity hx
    exact (hrx ▸ h) ▸ Submodule.smul_mem S r (Submodule.subset_span (Set.mem_singleton _))
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (by rw [ht]; trivial : rightTangent (rapidityVec θ) ∈ S)
    have ho := lorentzInner_rightTangent_orth (rapidityVec θ)
    rw [← hc, lorentzInner_smul_left,
      (mem_unitHyperbola_iff.mp (rapidityVec_mem_unitHyperbola θ)).1] at ho
    have hs := lorentzInner_rightTangent_self (rapidityVec_mem_unitHyperbola θ)
    rw [← hc, show c = 0 by linarith, zero_smul, lorentzInner_apply] at hs; norm_num at hs

private lemma affineLine_measure_zero (a : Fin 2 → ℝ) (ha : a ≠ 0) :
    MeasureTheory.volume (orthLine a) = 0 := by
  let H : AffineSubspace ℝ (Fin 2 → ℝ) := AffineSubspace.mk' a (LinearMap.ker (lorentzBilin a))
  have hH : (H : Set (Fin 2 → ℝ)) = orthLine a := by
    ext x; rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub,
      sub_eq_zero, mem_orthLine_iff]; change lorentzBilin a x = lorentzBilin a a ↔ _
    rw [← lorentzInner_def, ← lorentzInner_def, lorentzInner_comm a x]
  rw [← hH]; refine MeasureTheory.Measure.addHaar_affineSubspace _ H fun ht ↦ ?_
  obtain ⟨w, hw⟩ : ∃ w : Fin 2 → ℝ, lorentzInner a w ≠ 0 := by
    by_contra h0; push Not at h0
    exact ha (nondegenerate_lorentzBilin.1 a fun y ↦ by rw [← lorentzInner_def]; exact h0 y)
  have hm : a + w ∈ (H : Set (Fin 2 → ℝ)) := ht ▸ Set.mem_univ _
  rw [hH, mem_orthLine_iff, lorentzInner_def, map_add, LinearMap.add_apply, ← lorentzInner_def,
    ← lorentzInner_def, lorentzInner_comm w a] at hm; exact hw (by linarith)

private lemma mem_coareaTriangle_elim {n : ℕ} [NeZero n] {t : ℝ} {η : Fin 2 → ℝ}
    (hη : η ∈ unitHyperbola) {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i) (hsum : ∑ i, φ i = t)
    {h : Fin n → ℝ} (hh_cone : h ∈ closedSupportCone φ) (hh : ∀ i, 0 < h i)
    {i : Fin n} {x : Fin 2 → ℝ} (hxi : x ∈ coareaTriangle η φ h i) :
    (x = 0 ∨ (x ∈ futureCone ∧ rayRapidity x ∈ Set.Icc (rayRapidity (leftEdgeVertex
      (fundamentalNormals η φ i) (φ (cyclicPrev i)) (h (cyclicPrev i)) (h i))) (rayRapidity
      (edgeVertex (fundamentalNormals η φ i) (φ i) (h i) (h (cyclicNext i)))))) ∧
      -lorentzInner x (fundamentalNormals η φ i) ≤ h i := by
  have hv := coareaTriangle_vertices_mem_futureCone hη hφ hsum hh_cone hh i
  have hl := mem_closedSupportCone_iff.mp hh_cone i; rw [formalEdgeLength_def] at hl
  exact mem_triangle_mem_futureCone_and_rayRapidity (fundamentalNormals_mem_unitHyperbola hη φ i)
    (hh i) hl hv.1 hv.2 hxi

/-- The Lebesgue area of `coareaSector η φ h` equals `ENNReal.ofReal (coarea φ h)`. -/
theorem volume_coareaSector {n : ℕ} {η : Fin 2 → ℝ} (hη : η ∈ unitHyperbola)
    {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i) {h : Fin n → ℝ} (hh_cone : h ∈ closedSupportCone φ)
    (hh : ∀ i, 0 ≤ h i) :
    MeasureTheory.volume (coareaSector η φ h) = ENNReal.ofReal (coarea φ h) := by
  rcases n with _ | m; · simp [coareaSector_def, coarea_def]
  have hT_vol (i : Fin (m + 1)) : MeasureTheory.volume (coareaTriangle η φ h i) =
      ENNReal.ofReal ((1 / 2 : ℝ) * formalEdgeLength φ i h * h i) := by
    have hi := fundamentalNormals_mem_unitHyperbola hη φ i
    rw [coareaTriangle, leftEdgeVertex_eq_signedDist hi, edgeVertex_eq_signedDist hi,
      volume_convexHull_zero_orthLine_segment hi (hh i) (signedDist_neg_le hi (by
        simpa [formalEdgeLength_def] using mem_closedSupportCone_iff.mp hh_cone i)),
      show rightSignedDist (fundamentalNormals η φ i) (φ i) (h i) (h (cyclicNext i)) -
        (-leftSignedDist (fundamentalNormals η φ i) (φ (cyclicPrev i)) (h (cyclicPrev i))
          (h i)) = formalEdgeLength φ i h by
        rw [leftSignedDist_eq hi, rightSignedDist_eq hi, formalEdgeLength_def]; ring]
  rcases eq_or_ne h 0 with rfl | hh_ne
  · simp [coareaSector, coareaTriangle, leftEdgeVertex_def, edgeVertex_def]
  have hh_pos := pos_of_mem_closedSupportCone_ne_zero hφ hh_cone hh_ne
  let t : ℝ := ∑ i, φ i; have hsum : ∑ i, φ i = t := rfl
  have hdisj_lt {i j : Fin (m + 1)} (hlt : i < j) : MeasureTheory.AEDisjoint MeasureTheory.volume
      (coareaTriangle η φ h i) (coareaTriangle η φ h j) := by
    have hbi := rayRapidity_coareaTriangle_lt hη hφ hsum hh_cone hh_pos hlt
    refine MeasureTheory.measure_mono_null (fun x ⟨hxi, hxj⟩ ↦ ?_)
      (MeasureTheory.measure_union_null (MeasureTheory.measure_singleton 0)
        (rayRapidity_const_measure_zero
          (rayRapidity (edgeVertex (fundamentalNormals η φ i) (φ i) (h i)
            (h (cyclicNext i))))))
    rcases (mem_coareaTriangle_elim hη hφ hsum hh_cone hh_pos hxi).1 with rfl | ⟨hxf, hri⟩
    · exact Or.inl rfl
    rcases (mem_coareaTriangle_elim hη hφ hsum hh_cone hh_pos hxj).1 with rfl | ⟨-, hrj⟩
    · exact Or.inl rfl
    exact Or.inr ⟨hxf, le_antisymm hri.2 (hbi.trans hrj.1)⟩
  rw [coareaSector, MeasureTheory.measure_iUnion₀ (fun i j hij ↦ (lt_trichotomy i j).elim
      hdisj_lt fun g ↦ g.elim (absurd · hij) fun gt ↦ (hdisj_lt gt).symm)
    fun i ↦ (((Set.finite_singleton _).insert _).insert _).isClosed_convexHull ℝ
      |>.measurableSet.nullMeasurableSet, tsum_fintype]
  simp_rw [hT_vol]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (by norm_num)
      (mem_closedSupportCone_iff.mp hh_cone i)) (hh i), coarea_eq_half_sum, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma coareaSector_inter_eq_Icc {n : ℕ} [NeZero n] {t : ℝ} {η : Fin 2 → ℝ}
    (hη : η ∈ unitHyperbola) {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i) (hsum : ∑ i, φ i = t)
    {h : Fin n → ℝ} (hh_cone : h ∈ closedSupportCone φ) (hh : ∀ i, 0 < h i) :
    let α₀ := rayRapidity (leftEdgeVertex (fundamentalNormals η φ 0) (φ (cyclicPrev 0))
      (h (cyclicPrev 0)) (h 0))
    coareaSector η φ h ∩ (futureCone \ tConvexPolygon t (fundamentalNormals η φ) h) =
      (futureCone \ tConvexPolygon t (fundamentalNormals η φ) h) ∩
        rayRapidity ⁻¹' Set.Icc α₀ (α₀ + t) := by
  have hc := iUnion_Icc_chain (rayRapidity_coareaTriangle_le hη hφ hsum hh_cone hh)
    (fun i hi ↦ rayRapidity_coareaTriangle_step η hφ hsum h hi) t fun i hi ↦ by
      have hv0 := leftVertex_eq_polygonVertex η hsum hφ h 1 0
      rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne, sub_self, polygonVertex_def, Int.cast_zero,
        zero_mul, hypTransMatrix_zero, Matrix.one_mulVec, Int.cast_one, one_mul] at hv0
      rw [← cyclicPrev_eq_iff_eq_cyclicNext.mpr (cyclicNext_eq_zero_of_eq hi).symm, ← hv0,
        rayRapidity_hypTransMatrix
          (coareaTriangle_vertices_mem_futureCone hη hφ hsum hh_cone hh 0).1]
  ext x; simp only [Set.mem_inter_iff, coareaSector, Set.mem_iUnion, Set.mem_preimage]
  refine ⟨fun ⟨⟨i, hxi⟩, hx⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hrap⟩ ↦ ?_⟩
  · rcases (mem_coareaTriangle_elim hη hφ hsum hh_cone hh hxi).1 with rfl | ⟨-, hri⟩
    · exact absurd (mem_futureCone_iff.mp hx.1).2 (lt_irrefl 0)
    · exact hc ▸ Set.mem_iUnion.mpr ⟨i, hri⟩
  · rw [← hc, Set.mem_iUnion] at hrap; obtain ⟨i, hri⟩ := hrap
    exact ⟨⟨i, mem_triangle_of_mem_futureCone_sdiff hη hφ hsum hh_cone hh i hx hri⟩, hx⟩

/-- The fundamental domain `coareaSector η φ h ∩ (futureCone \ P)` has Lebesgue area equal to
`ENNReal.ofReal (coarea φ h)` (both for `volume` and `volume.restrict (futureCone \ P)`). -/
theorem volume_coareaSector_inter {n : ℕ} [NeZero n] {t : ℝ} {η : Fin 2 → ℝ}
    (hη : η ∈ unitHyperbola) {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i) (hsum : ∑ i, φ i = t)
    {h : Fin n → ℝ} (hh_cone : h ∈ closedSupportCone φ) (hh : ∀ i, 0 < h i) :
    let P := tConvexPolygon t (fundamentalNormals η φ) h
    MeasureTheory.volume (coareaSector η φ h ∩ (futureCone \ P)) = ENNReal.ofReal (coarea φ h) ∧
      (MeasureTheory.volume.restrict (futureCone \ P))
        (coareaSector η φ h ∩ (futureCone \ P)) = ENNReal.ofReal (coarea φ h) := by
  dsimp only; set P := tConvexPolygon t (fundamentalNormals η φ) h
  set S := coareaSector η φ h ∩ (futureCone \ P)
  have hdiff : MeasureTheory.volume (coareaSector η φ h \ (futureCone \ P)) = 0 :=
    MeasureTheory.measure_mono_null (fun x ⟨hxc, hx_not⟩ ↦ by
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxc
      have htri := mem_coareaTriangle_elim hη hφ hsum hh_cone hh hxi
      rcases htri.1 with rfl | ⟨hxf, _⟩; · exact Or.inl rfl
      have hxP : x ∈ P := by by_contra hP; exact hx_not ⟨hxf, hP⟩
      have hh0 := mem_elemTConvexPolygon_iff.mp (mem_tConvexPolygon_iff.mp hxP i) 0
      have hi_η := fundamentalNormals_mem_unitHyperbola hη φ i
      rw [Int.cast_zero, zero_mul, hypTransMatrix_zero, Matrix.one_mulVec,
        mem_inwardHalfPlane_smul_iff_of_mem_unitHyperbola hi_η (hh i)] at hh0
      exact Or.inr (Set.mem_iUnion.mpr
        ⟨i, (mem_orthLine_smul_iff_of_mem_unitHyperbola hi_η (hh i)).mpr (by linarith [htri.2])⟩))
      (MeasureTheory.measure_union_null (MeasureTheory.measure_singleton 0)
        (MeasureTheory.measure_iUnion_null fun i ↦
          affineLine_measure_zero (h i • fundamentalNormals η φ i) fun h0 ↦ by
            have hz := congrArg (fun v ↦ lorentzInner v v) h0
            rw [lorentzInner_smul_left, lorentzInner_smul_right, (mem_unitHyperbola_iff.mp
              (fundamentalNormals_mem_unitHyperbola hη φ i)).1, lorentzInner_apply] at hz
            simp only [Pi.zero_apply, mul_zero, sub_self] at hz; nlinarith [hh i]))
  have hvol : MeasureTheory.volume S = ENNReal.ofReal (coarea φ h) := by
    rw [MeasureTheory.measure_congr (MeasureTheory.ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr
      Set.inter_subset_left, MeasureTheory.measure_empty], by rwa [show coareaSector η φ h \ S =
      coareaSector η φ h \ (futureCone \ P) by ext; simp [S]]⟩)]
    exact volume_coareaSector hη hφ hh_cone fun i ↦ (hh i).le
  have hSm : MeasurableSet S := by
    rw [show S = (futureCone \ P) ∩ rayRapidity ⁻¹' Set.Icc _ _ from
      coareaSector_inter_eq_Icc hη hφ hsum hh_cone hh]
    exact (isOpen_futureCone.measurableSet.diff
      (isClosed_tConvexPolygon _ _ _).measurableSet).inter
        (measurableSet_Icc.preimage measurable_rayRapidity)
  exact ⟨hvol, by rw [MeasureTheory.Measure.restrict_apply hSm,
    Set.inter_eq_left.mpr Set.inter_subset_right, hvol]⟩

private lemma hypTransGroup_smul_eq {t : ℝ} (g : hypTransGroup t) :
    ∃ k : ℤ, ∀ x, g • x = (hypTransMatrix ((k : ℝ) * t)).mulVec x := by
  obtain ⟨k, hk⟩ := mem_hypTransGroup_iff.mp g.2; exact ⟨k, fun x ↦ by
    change (g : GL (Fin 2) ℝ) • x = _; rw [← hk, hypTransGL_zpow, coe_hypTransGL_mulVec]⟩

private lemma hypTransGroup_smul_mem_futureCone_sdiff {t : ℝ} {n : ℕ} (η : Fin n → (Fin 2 → ℝ))
    (h : Fin n → ℝ) (g : hypTransGroup t) {x : Fin 2 → ℝ} :
    g • x ∈ futureCone \ tConvexPolygon t η h ↔ x ∈ futureCone \ tConvexPolygon t η h := by
  obtain ⟨k, hgx⟩ := hypTransGroup_smul_eq g
  refine ⟨fun ⟨hf, hp⟩ ↦ ⟨?_, fun hx ↦ hp (image_hypTransGroup_tConvexPolygon η h g.2 ▸
      Set.mem_image_of_mem _ hx)⟩, fun ⟨hf, hp⟩ ↦
    ⟨(hgx x) ▸ mem_futureCone_hypTransMatrix hf, fun hx ↦ hp ?_⟩⟩
  · have h1 := mem_futureCone_hypTransMatrix (t := -((k : ℝ) * t)) ((hgx x) ▸ hf)
    rwa [mulVec_hypTransMatrix_neg_cancel] at h1
  · have h1 : (g⁻¹ : GL (Fin 2) ℝ) • ((g : GL (Fin 2) ℝ) • x) ∈ tConvexPolygon t η h :=
      image_hypTransGroup_tConvexPolygon η h (inv_mem g.2) ▸ Set.mem_image_of_mem _ hx
    rwa [inv_smul_smul] at h1

private lemma measurableConstSMul_hypTransGroup (t : ℝ) :
    MeasurableConstSMul (hypTransGroup t) (Fin 2 → ℝ) :=
  ⟨fun g ↦ (LinearMap.continuous_of_finiteDimensional
    (Matrix.toLin' (g.1 : Matrix (Fin 2) (Fin 2) ℝ))).measurable⟩

private lemma smulInvariantMeasure_hypTransGroup_restrict {t : ℝ} {n : ℕ}
    (η : Fin n → (Fin 2 → ℝ)) (h : Fin n → ℝ) :
    MeasureTheory.SMulInvariantMeasure (hypTransGroup t) (Fin 2 → ℝ)
      (MeasureTheory.volume.restrict (futureCone \ tConvexPolygon t η h)) := by
  refine ⟨fun g s hs ↦ ?_⟩; obtain ⟨k, hgi⟩ := hypTransGroup_smul_eq g⁻¹
  have hpre : (fun x : Fin 2 → ℝ ↦ g • x) ⁻¹' s = (hypTransMatrix ((k : ℝ) * t)).mulVec '' s := by
    ext x; simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun hm ↦ ⟨g • x, hm, by rw [← hgi, inv_smul_smul]⟩,
      fun ⟨y, hy, hyx⟩ ↦ by rw [← hgi] at hyx; rwa [← hyx, smul_inv_smul]⟩
  have hinv : (hypTransMatrix ((k : ℝ) * t)).mulVec '' (futureCone \ tConvexPolygon t η h) =
      futureCone \ tConvexPolygon t η h := by
    ext y; simp only [Set.mem_image]
    exact ⟨fun ⟨x, hx, hx'⟩ ↦ hx' ▸ (hgi x ▸ (hypTransGroup_smul_mem_futureCone_sdiff η h
        g⁻¹).mpr hx), fun hy ↦ ⟨g • y, (hypTransGroup_smul_mem_futureCone_sdiff η h g).mpr hy,
        by rw [← hgi, inv_smul_smul]⟩⟩
  rw [MeasureTheory.Measure.restrict_apply ((measurableConstSMul_hypTransGroup
      t).measurable_const_smul g hs), MeasureTheory.Measure.restrict_apply hs, hpre]
  conv_lhs => rw [← hinv, ← Set.image_inter (Function.LeftInverse.injective
    (mulVec_hypTransMatrix_neg_cancel _)), volume_image_hypTransMatrix]

/-- **Fundamental domain theorem** (`polymink3b.tex`, lines 500–504):
`coareaSector η φ h ∩ (futureCone \ P)` is a fundamental domain for `hypTransGroup t` acting on
`futureCone \ P` with respect to `volume.restrict (futureCone \ P)`. -/
theorem isFundamentalDomain_coareaSector_inter {n : ℕ} [NeZero n] {t : ℝ} {η : Fin 2 → ℝ}
    (hη : η ∈ unitHyperbola) {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i) (hsum : ∑ i, φ i = t)
    {h : Fin n → ℝ} (hh_cone : h ∈ closedSupportCone φ) (hh : ∀ i, 0 < h i) :
    let P := tConvexPolygon t (fundamentalNormals η φ) h
    MeasureTheory.IsFundamentalDomain (hypTransGroup t) (coareaSector η φ h ∩ (futureCone \ P))
      (MeasureTheory.volume.restrict (futureCone \ P)) := by
  dsimp only; set P := tConvexPolygon t (fundamentalNormals η φ) h
  set S := coareaSector η φ h ∩ (futureCone \ P)
  set α₀ := rayRapidity (leftEdgeVertex (fundamentalNormals η φ 0) (φ (cyclicPrev 0))
    (h (cyclicPrev 0)) (h 0))
  have hS_eq : S = (futureCone \ P) ∩ rayRapidity ⁻¹' Set.Icc α₀ (α₀ + t) :=
    coareaSector_inter_eq_Icc hη hφ hsum hh_cone hh
  have hdom : MeasurableSet (futureCone \ P) :=
    isOpen_futureCone.measurableSet.diff (isClosed_tConvexPolygon t _ h).measurableSet
  have ht_pos : 0 < t := hsum ▸ Finset.sum_pos (fun j _ ↦ hφ j) ⟨0, Finset.mem_univ 0⟩
  have hcov : ∀ᵐ x ∂(MeasureTheory.volume.restrict (futureCone \ P)),
      ∃ g : hypTransGroup t, g • x ∈ S := (MeasureTheory.ae_restrict_mem hdom).mono fun x hx ↦ by
    let k : ℤ := -⌊(rayRapidity x - α₀) / t⌋
    let g : hypTransGroup t := ⟨hypTransGL t ^ k, mem_hypTransGroup_iff.mpr ⟨k, rfl⟩⟩
    refine ⟨g, hS_eq ▸ ⟨(hypTransGroup_smul_mem_futureCone_sdiff _ _ g).mpr hx, ?_⟩⟩
    rw [Set.mem_preimage, show g • x = (hypTransMatrix ((k : ℝ) * t)).mulVec x by
        change (hypTransGL t ^ k) • x = _; rw [hypTransGL_zpow, coe_hypTransGL_mulVec],
      rayRapidity_hypTransMatrix hx.1, Set.mem_Icc]
    have hk_le := (le_div_iff₀ ht_pos).mp (Int.floor_le ((rayRapidity x - α₀) / t))
    have hlt_k := (div_lt_iff₀ ht_pos).mp (Int.lt_floor_add_one ((rayRapidity x - α₀) / t))
    dsimp [k]; push_cast; exact ⟨by linarith, by linarith⟩
  have hdisj (g : hypTransGroup t) (hg_ne : g ≠ 1) :
      MeasureTheory.AEDisjoint (MeasureTheory.volume.restrict (futureCone \ P)) (g • S) S := by
    obtain ⟨k, hgk⟩ := mem_hypTransGroup_iff.mp g.2
    have hk_ne : k ≠ 0 := fun hk0 ↦ hg_ne (Subtype.ext (by rw [← hgk, hk0, zpow_zero]; rfl))
    have hinter : (g • S) ∩ S ⊆ {x : Fin 2 → ℝ | x ∈ futureCone ∧ rayRapidity x = α₀} ∪
        {x : Fin 2 → ℝ | x ∈ futureCone ∧ rayRapidity x = α₀ + t} := by
      rintro y ⟨hyg, hyS⟩; rw [Set.mem_smul_set_iff_inv_smul_mem] at hyg; rw [hS_eq] at hyg hyS
      have hrap : rayRapidity y + (-k : ℝ) * t ∈ Set.Icc α₀ (α₀ + t) := by
        have h2 := (show g⁻¹ • y = (hypTransMatrix ((-k : ℤ) * t)).mulVec y by
          change (g⁻¹ : GL (Fin 2) ℝ) • y = _
          rw [show (g : GL (Fin 2) ℝ) = hypTransGL t ^ k from hgk.symm, ← zpow_neg,
            hypTransGL_zpow, coe_hypTransGL_mulVec, Int.cast_neg]) ▸ hyg.2
        rw [Set.mem_preimage, rayRapidity_hypTransMatrix hyS.1.1] at h2; simpa [neg_mul] using h2
      rcases lt_or_gt_of_ne hk_ne with hk_neg | hk_pos
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
        exact Or.inl ⟨hyS.1.1, le_antisymm (by nlinarith [hrap.2, ht_pos]) hyS.2.1⟩
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hk_pos
        exact Or.inr ⟨hyS.1.1, le_antisymm hyS.2.2 (by nlinarith [hrap.1, ht_pos])⟩
    rw [MeasureTheory.AEDisjoint,
      MeasureTheory.Measure.restrict_apply_eq_zero' hdom.nullMeasurableSet]
    exact MeasureTheory.measure_mono_null (Set.inter_subset_left.trans hinter)
      (MeasureTheory.measure_union_null (rayRapidity_const_measure_zero α₀)
        (rayRapidity_const_measure_zero (α₀ + t)))
  have := measurableConstSMul_hypTransGroup t
  have := smulInvariantMeasure_hypTransGroup_restrict (t := t) (fundamentalNormals η φ) h
  exact MeasureTheory.IsFundamentalDomain.mk''
    (hS_eq ▸ hdom.inter (measurableSet_Icc.preimage measurable_rayRapidity)).nullMeasurableSet
    hcov hdisj fun g ↦ (MeasureTheory.measurePreserving_smul g _).quasiMeasurePreserving

/-- Any fundamental domain `D'` for `hypTransGroup t` acting on `futureCone \ P` has restricted
Lebesgue measure equal to `ENNReal.ofReal (coarea φ h)` (`polymink3b.tex`, lines 501–505). -/
theorem volume_eq_coarea_of_isFundamentalDomain {n : ℕ} [NeZero n] {t : ℝ} {η : Fin 2 → ℝ}
    (hη : η ∈ unitHyperbola) {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i) (hsum : ∑ i, φ i = t)
    {h : Fin n → ℝ} (hh_cone : h ∈ closedSupportCone φ) (hh : ∀ i, 0 < h i)
    {D' : Set (Fin 2 → ℝ)} (hD' : MeasureTheory.IsFundamentalDomain (hypTransGroup t) D'
      (MeasureTheory.volume.restrict
        (futureCone \ tConvexPolygon t (fundamentalNormals η φ) h))) :
    (MeasureTheory.volume.restrict
        (futureCone \ tConvexPolygon t (fundamentalNormals η φ) h)) D' =
      ENNReal.ofReal (coarea φ h) := by
  have : Countable (hypTransGroup t) := Function.Surjective.countable (α := ℤ)
    (f := fun k ↦ (⟨hypTransGL t ^ k, mem_hypTransGroup_iff.mpr ⟨k, rfl⟩⟩ : hypTransGroup t))
    fun ⟨_, hg⟩ ↦ let ⟨k, hk⟩ := mem_hypTransGroup_iff.mp hg; ⟨k, Subtype.ext hk⟩
  have := measurableConstSMul_hypTransGroup t
  have := smulInvariantMeasure_hypTransGroup_restrict (t := t) (fundamentalNormals η φ) h
  rw [hD'.measure_eq (isFundamentalDomain_coareaSector_inter hη hφ hsum hh_cone hh)]
  exact (volume_coareaSector_inter hη hφ hsum hh_cone hh).2

/-- If a fundamental domain `D'` is additionally a subset of `futureCone \ P`, its planar Lebesgue
measure `MeasureTheory.volume D'` equals `ENNReal.ofReal (coarea φ h)`. -/
theorem volume_eq_coarea_of_isFundamentalDomain_subset {n : ℕ} [NeZero n] {t : ℝ}
    {η : Fin 2 → ℝ} (hη : η ∈ unitHyperbola) {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i)
    (hsum : ∑ i, φ i = t) {h : Fin n → ℝ} (hh_cone : h ∈ closedSupportCone φ)
    (hh : ∀ i, 0 < h i) {D' : Set (Fin 2 → ℝ)} (hD'_sub : D' ⊆
      futureCone \ tConvexPolygon t (fundamentalNormals η φ) h)
    (hD' : MeasureTheory.IsFundamentalDomain (hypTransGroup t) D'
      (MeasureTheory.volume.restrict
        (futureCone \ tConvexPolygon t (fundamentalNormals η φ) h))) :
    MeasureTheory.volume D' = ENNReal.ofReal (coarea φ h) := by
  have heq := volume_eq_coarea_of_isFundamentalDomain hη hφ hsum hh_cone hh hD'
  rwa [MeasureTheory.Measure.restrict_apply₀ hD'.nullMeasurableSet,
    Set.inter_eq_left.mpr hD'_sub] at heq

/-- Positive scalar multiplication of support numbers corresponds to dilation of the `t`-convex
polygon. -/
theorem pos_smul_image_tConvexPolygon {c : ℝ} (hc : 0 < c) (t : ℝ) {n : ℕ}
    (η : Fin n → (Fin 2 → ℝ)) (h : Fin n → ℝ) :
    (c • ·) '' tConvexPolygon t η h = tConvexPolygon t η (c • h) := by
  have hsm (a x : Fin 2 → ℝ) : c • x ∈ inwardHalfPlane (c • a) ↔ x ∈ inwardHalfPlane a := by
    simp only [mem_inwardHalfPlane_iff, lorentzInner_smul_left, lorentzInner_smul_right,
      ← mul_assoc, mul_le_mul_iff_right₀ (mul_pos hc hc)]
  ext y; simp only [Set.mem_image, mem_tConvexPolygon_iff, mem_elemTConvexPolygon_iff,
    Pi.smul_apply, smul_eq_mul]; refine ⟨?_, fun hy ↦ ⟨c⁻¹ • y, fun i k ↦ ?_,
      smul_inv_smul₀ hc.ne' y⟩⟩
  · rintro ⟨x, hx, rfl⟩ i k; rw [mul_smul, Matrix.mulVec_smul, hsm]; exact hx i k
  · have hyi := hy i k; rwa [mul_smul, Matrix.mulVec_smul, ← smul_inv_smul₀ hc.ne' y, hsm] at hyi

/-- **Polygon reversed Minkowski inequality** (`polymink3b.tex`, Corollary at lines 565–568):
for `t`-convex polygons with parallel fundamental edges (`h, k ∈ openSupportCone φ`),
`mixedCoarea φ h k ^ 2 ≤ coarea φ h * coarea φ k`, with equality if and only if the polygons are
positively homothetic. -/
theorem tConvexPolygon_reversed_minkowski {n : ℕ} [NeZero n] {t : ℝ} {η : Fin 2 → ℝ}
    (hη : η ∈ unitHyperbola) {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i) (hsum : ∑ i, φ i = t)
    {h k : Fin n → ℝ} (hh : h ∈ openSupportCone φ) (hk : k ∈ openSupportCone φ) :
    (mixedCoarea φ h k) ^ 2 ≤ coarea φ h * coarea φ k ∧
      ((mixedCoarea φ h k) ^ 2 = coarea φ h * coarea φ k ↔ ∃ c : ℝ, 0 < c ∧
        tConvexPolygon t (fundamentalNormals η φ) h =
          (c • ·) '' tConvexPolygon t (fundamentalNormals η φ) k) := by
  have hh_pos := pos_of_forall_formalEdgeLength_pos hφ (mem_openSupportCone_iff.mp hh)
  have hk_pos := pos_of_forall_formalEdgeLength_pos hφ (mem_openSupportCone_iff.mp hk)
  refine ⟨mixedCoarea_sq_le_coarea_mul_coarea hφ h k, ?_⟩
  rw [mixedCoarea_sq_eq_iff_exists_pos_smul hφ hh_pos hk_pos]; refine ⟨?_, ?_⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, hc, (pos_smul_image_tConvexPolygon hc t (fundamentalNormals η φ) k).symm⟩
  · rintro ⟨c, hc, heq⟩
    rw [pos_smul_image_tConvexPolygon hc t (fundamentalNormals η φ) k] at heq
    exact ⟨c, hc, tConvexPolygon_injective_on_openSupportCone hη hφ hsum hh
      (smul_mem_openSupportCone hc hk) heq⟩

end GeometricCoarea

end

end Papers.arxiv_1111_3511
