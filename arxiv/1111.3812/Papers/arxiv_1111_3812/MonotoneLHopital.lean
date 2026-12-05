
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matti Vuorinen, Xiaohui Zhang, "On exterior
   moduli of quadrilaterals and special functions", arXiv:1111.3812v4,
   https://arxiv.org/abs/1111.3812. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.MeanValue

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Monotone Form of l'Hôpital's Rule (Lemma 2.17)

This module formalizes Lemma 2.17 (the monotone form of l'Hôpital's rule, originally due
to Anderson, Vamanamurthy, and Vuorinen 1997, Theorem 1.25) from Section 2 of Matti Vuorinen and
Xiaohui Zhang, *On exterior moduli of quadrilaterals and special functions* (`arXiv:1111.3812v4`):

If $f, g : [a, b] \to \mathbb{R}$ are continuous on $[a, b]$ and differentiable on $(a, b)$ with
$g'(x) \neq 0$ on $(a, b)$, and if $f'(x) / g'(x)$ is (strictly) increasing or decreasing on
$(a, b)$, then both
$$x \mapsto \frac{f(x) - f(a)}{g(x) - g(a)} \qquad \text{and} \qquad
  x \mapsto \frac{f(x) - f(b)}{g(x) - g(b)}$$
inherit the same (strict) monotonicity on $(a, b]$ and $[a, b)$, respectively.

We also provide one-sided limit variants on $(a, b)$ (for functions defined on $(a, b)$ with
right limits at $a^+$ or left limits at $b^-$), which apply directly to elliptic-integral quotients
on $(0, 1)$.

## Main declarations

* `mlr_monotoneOn_left_Ioo`, `mlr_strictMonoOn_left_Ioo`,
  `mlr_antitoneOn_left_Ioo`, `mlr_strictAntiOn_left_Ioo`:
  one-sided limit versions of Lemma 2.17 for $(f(x) - L_f)/(g(x) - L_g)$ on $(a, b)$.
* `mlr_monotoneOn_left`, `mlr_strictMonoOn_left`,
  `mlr_antitoneOn_left`, `mlr_strictAntiOn_left`:
  Lemma 2.17 for $(f(x) - f(a))/(g(x) - g(a))$ on $(a, b]$.
* `mlr_monotoneOn_right_Ioo`, `mlr_strictMonoOn_right_Ioo`,
  `mlr_antitoneOn_right_Ioo`, `mlr_strictAntiOn_right_Ioo`:
  one-sided limit versions of Lemma 2.17 for $(f(x) - R_f)/(g(x) - R_g)$ on $(a, b)$.
* `mlr_monotoneOn_right`, `mlr_strictMonoOn_right`,
  `mlr_antitoneOn_right`, `mlr_strictAntiOn_right`:
  Lemma 2.17 for $(f(x) - f(b))/(g(x) - g(b))$ on $[a, b)$.

## Source correspondence

* `vz20130411.tex` (`arXiv:1111.3812v4`):
  - Lemma 2.17: `mlr_monotoneOn_left`, `mlr_strictMonoOn_left`,
    `mlr_antitoneOn_left`, `mlr_strictAntiOn_left`, `mlr_monotoneOn_right`,
    `mlr_strictMonoOn_right`, `mlr_antitoneOn_right`, `mlr_strictAntiOn_right`.
-/

public section

namespace Papers.arxiv_1111_3812

open Filter Set
open scoped Topology

private lemma hasDerivAt_nonneg_of_isMinOn_left {g : ℝ → ℝ} {d u v : ℝ} (huv : u < v)
    (hmin : IsMinOn g (Icc u v) u) (hd : HasDerivAt g d u) : 0 ≤ d := by
  have h_gt : Tendsto (slope g u) (𝓝[>] u) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono _ (fun _ ht ↦ ne_of_gt ht))
  refine ge_of_tendsto h_gt ?_
  filter_upwards [Ioo_mem_nhdsGT huv] with t ht
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.2 (hmin ⟨ht.1.le, ht.2.le⟩)) (sub_nonneg.2 ht.1.le)

private lemma hasDerivAt_nonpos_of_isMinOn_right {g : ℝ → ℝ} {d u v : ℝ} (huv : u < v)
    (hmin : IsMinOn g (Icc u v) v) (hd : HasDerivAt g d v) : d ≤ 0 := by
  have h_lt : Tendsto (slope g v) (𝓝[<] v) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono _ (fun _ ht ↦ ne_of_lt ht))
  refine le_of_tendsto h_lt ?_
  filter_upwards [Ioo_mem_nhdsLT huv] with t ht
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hmin ⟨ht.1.le, ht.2.le⟩))
    (sub_nonpos.2 ht.2.le)

private lemma hasDerivAt_ne_zero_same_sign {g g' : ℝ → ℝ} {a b : ℝ}
    (hgg' : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x) (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0)
    {c d : ℝ} (hc : c ∈ Ioo a b) (hd : d ∈ Ioo a b) :
    0 < g' c * g' d := by
  by_contra hle
  push Not at hle
  have hdiff : DifferentiableOn ℝ g (Ioo a b) :=
    fun x hx ↦ (hgg' x hx).differentiableAt.differentiableWithinAt
  have hcont : ContinuousOn g (Ioo a b) := hdiff.continuousOn
  suffices h : ∀ u v, u ∈ Ioo a b → v ∈ Ioo a b → u < v → g' u * g' v ≤ 0 → False by
    rcases lt_trichotomy c d with hcd | rfl | hdc
    · exact h c d hc hd hcd hle
    · exact not_lt_of_ge hle (mul_self_pos.2 (hg' c hc))
    · exact h d c hd hc hdc (by rwa [mul_comm])
  intro u v hu hv huv huv_le
  have hsub : Icc u v ⊆ Ioo a b := fun x hx ↦ ⟨hu.1.trans_le hx.1, hx.2.trans_lt hv.2⟩
  have hcont_uv : ContinuousOn g (Icc u v) := hcont.mono hsub
  have hu_ne : g' u ≠ 0 := hg' u hu
  have hv_ne : g' v ≠ 0 := hg' v hv
  have hneg : g' u * g' v < 0 := lt_of_le_of_ne huv_le (mul_ne_zero hu_ne hv_ne)
  rcases lt_or_gt_of_ne hu_ne with hu_neg | hu_pos
  · have hv_pos : 0 < g' v := by
      by_contra hv_le; push Not at hv_le
      linarith [mul_nonneg_of_nonpos_of_nonpos hu_neg.le hv_le]
    obtain ⟨w, hw, hw_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 huv.le) hcont_uv
    have hw_ne_u : w ≠ u := by
      rintro rfl
      linarith [hasDerivAt_nonneg_of_isMinOn_left huv hw_min (hgg' w hu)]
    have hw_ne_v : w ≠ v := by
      rintro rfl
      linarith [hasDerivAt_nonpos_of_isMinOn_right huv hw_min (hgg' w hv)]
    have hw_ioo : w ∈ Ioo u v :=
      ⟨lt_of_le_of_ne hw.1 (Ne.symm hw_ne_u), lt_of_le_of_ne hw.2 hw_ne_v⟩
    have hloc : IsLocalMin g w := Filter.mem_of_superset (Icc_mem_nhds hw_ioo.1 hw_ioo.2) hw_min
    exact hg' w (hsub hw) (hloc.hasDerivAt_eq_zero (hgg' w (hsub hw)))
  · have hv_neg : g' v < 0 := by
      by_contra hv_ge; push Not at hv_ge
      linarith [mul_pos hu_pos (lt_of_le_of_ne hv_ge (Ne.symm hv_ne))]
    obtain ⟨w, hw, hw_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 huv.le) hcont_uv
    have hw_ne_u : w ≠ u := by
      rintro rfl
      linarith [hasDerivAt_nonneg_of_isMinOn_left huv hw_max.neg (hgg' w hu).neg]
    have hw_ne_v : w ≠ v := by
      rintro rfl
      linarith [hasDerivAt_nonpos_of_isMinOn_right huv hw_max.neg (hgg' w hv).neg]
    have hw_ioo : w ∈ Ioo u v :=
      ⟨lt_of_le_of_ne hw.1 (Ne.symm hw_ne_u), lt_of_le_of_ne hw.2 hw_ne_v⟩
    have hloc : IsLocalMax g w := Filter.mem_of_superset (Icc_mem_nhds hw_ioo.1 hw_ioo.2) hw_max
    exact hg' w (hsub hw) (hloc.hasDerivAt_eq_zero (hgg' w (hsub hw)))

private lemma continuousOn_extend_left {f f' : ℝ → ℝ} {a x lf : ℝ}
    (hff' : ∀ t ∈ Ioo a x, HasDerivAt f (f' t) t) (hfx : HasDerivAt f (f' x) x)
    (hfa : Tendsto f (𝓝[>] a) (𝓝 lf)) :
    ContinuousOn (fun t ↦ if t = a then lf else f t) (Icc a x) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hta
  · have h_ev : (fun s ↦ if s = a then lf else f s) =ᶠ[𝓝[>] a] f := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_gt hs))
    have h_gt : ContinuousWithinAt (fun s ↦ if s = a then lf else f s) (Ioi a) a := by
      rw [ContinuousWithinAt, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      exact hfa.congr' h_ev.symm
    exact (continuousWithinAt_Ioi_iff_Ici.mp h_gt).mono Icc_subset_Ici_self
  · have h_ev : (fun s ↦ if s = a then lf else f s) =ᶠ[𝓝 t] f := by
      filter_upwards [Ioi_mem_nhds hta] with s hs
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_gt hs))
    have hcont_t : ContinuousAt f t := by
      rcases lt_or_eq_of_le ht.2 with htx | rfl
      · exact (hff' t ⟨hta, htx⟩).continuousAt
      · exact hfx.continuousAt
    exact (hcont_t.congr h_ev.symm).continuousWithinAt

private lemma hasDerivAt_comp_neg {f f' : ℝ → ℝ} {a b u : ℝ}
    (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hu : -u ∈ Ioo a b) :
    HasDerivAt (fun t ↦ f (-t)) (-f' (-u)) u := by
  simpa [Function.comp_def] using (hff' (-u) hu).comp u (hasDerivAt_neg u)

private lemma mlr_left_aux {f f' g g' : ℝ → ℝ} {a b lfa lga : ℝ}
    (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hgg' : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0)
    (hfa : Tendsto f (𝓝[>] a) (𝓝 lfa)) (hga : Tendsto g (𝓝[>] a) (𝓝 lga))
    {x : ℝ} (hx : x ∈ Ioo a b) :
    g x - lga ≠ 0 ∧ 0 < g' x * (g x - lga) ∧
      ∃ c ∈ Ioo a x,
        HasDerivAt (fun t ↦ (f t - lfa) / (g t - lga))
          ((g' x * (g x - lga) * (f' x / g' x - f' c / g' c)) / (g x - lga) ^ 2) x := by
  have hx_sub : ∀ t ∈ Ioo a x, t ∈ Ioo a b := fun t ht ↦ ⟨ht.1, ht.2.trans hx.2⟩
  let f_ext : ℝ → ℝ := fun t ↦ if t = a then lfa else f t
  let g_ext : ℝ → ℝ := fun t ↦ if t = a then lga else g t
  have hfc_ext : ContinuousOn f_ext (Icc a x) :=
    continuousOn_extend_left (fun t ht ↦ hff' t (hx_sub t ht)) (hff' x hx) hfa
  have hgc_ext : ContinuousOn g_ext (Icc a x) :=
    continuousOn_extend_left (fun t ht ↦ hgg' t (hx_sub t ht)) (hgg' x hx) hga
  have hff'_ext : ∀ t ∈ Ioo a x, HasDerivAt f_ext (f' t) t := by
    intro t ht
    refine (hff' t (hx_sub t ht)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht.1] with s hs
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_gt hs))
  have hgg'_ext : ∀ t ∈ Ioo a x, HasDerivAt g_ext (g' t) t := by
    intro t ht
    refine (hgg' t (hx_sub t ht)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht.1] with s hs
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_gt hs))
  have hfa_ext : f_ext a = lfa := ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)
  have hga_ext : g_ext a = lga := ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)
  have hfx_ext : f_ext x = f x := ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_gt hx.1))
  have hgx_ext : g_ext x = g x := ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_gt hx.1))
  obtain ⟨d, hd, hd_slope⟩ := exists_hasDerivAt_eq_slope g_ext g' hx.1 hgc_ext hgg'_ext
  rw [hgx_ext, hga_ext] at hd_slope
  have hd_ab : d ∈ Ioo a b := hx_sub d hd
  have hgd_ne : g' d ≠ 0 := hg' d hd_ab
  have hgx_ne : g x - lga ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hd_slope
    exact hgd_ne hd_slope
  have hprod : 0 < g' x * (g x - lga) := by
    have hgx_eq : g x - lga = g' d * (x - a) := by
      rw [hd_slope, div_mul_cancel₀ _ (sub_ne_zero.2 hx.1.ne')]
    rw [hgx_eq, ← mul_assoc]
    exact mul_pos (hasDerivAt_ne_zero_same_sign hgg' hg' hx hd_ab) (sub_pos.2 hx.1)
  obtain ⟨c, hc, hc_ratio⟩ :=
    exists_ratio_hasDerivAt_eq_ratio_slope f_ext f' hx.1 hfc_ext hff'_ext g_ext g' hgc_ext hgg'_ext
  rw [hgx_ext, hga_ext, hfx_ext, hfa_ext] at hc_ratio
  have hc_ab : c ∈ Ioo a b := hx_sub c hc
  have hgc_ne : g' c ≠ 0 := hg' c hc_ab
  have hgx'_ne : g' x ≠ 0 := hg' x hx
  have hquot : (f x - lfa) / (g x - lga) = f' c / g' c := by
    rw [div_eq_div_iff hgx_ne hgc_ne]
    linarith
  have hd_num : HasDerivAt (fun t ↦ f t - lfa) (f' x) x := (hff' x hx).sub_const lfa
  have hd_den : HasDerivAt (fun t ↦ g t - lga) (g' x) x := (hgg' x hx).sub_const lga
  refine ⟨hgx_ne, hprod, c, hc, (hd_num.div hd_den hgx_ne).congr_deriv ?_⟩
  have hnum_eq : f' x * (g x - lga) - (f x - lfa) * g' x =
      g' x * (g x - lga) * (f' x / g' x - f' c / g' c) := by
    rw [← hquot]
    field_simp [hgx'_ne, hgx_ne]
  rw [hnum_eq]

private lemma antitoneOn_quot_of_monotoneOn {f g : ℝ → ℝ} {lf lg : ℝ} {s : Set ℝ}
    (h : MonotoneOn (fun x ↦ ((-f) x - -lf) / (g x - lg)) s) :
    AntitoneOn (fun x ↦ (f x - lf) / (g x - lg)) s := by
  intro x hx y hy hxy
  have h1 := h hx hy hxy
  dsimp only [Pi.neg_apply] at h1 ⊢
  linarith [show (-f x - -lf) / (g x - lg) = -((f x - lf) / (g x - lg)) by ring,
    show (-f y - -lf) / (g y - lg) = -((f y - lf) / (g y - lg)) by ring]

private lemma strictAntiOn_quot_of_strictMonoOn {f g : ℝ → ℝ} {lf lg : ℝ} {s : Set ℝ}
    (h : StrictMonoOn (fun x ↦ ((-f) x - -lf) / (g x - lg)) s) :
    StrictAntiOn (fun x ↦ (f x - lf) / (g x - lg)) s := by
  intro x hx y hy hxy
  have h1 := h hx hy hxy
  dsimp only [Pi.neg_apply] at h1 ⊢
  linarith [show (-f x - -lf) / (g x - lg) = -((f x - lf) / (g x - lg)) by ring,
    show (-f y - -lf) / (g y - lg) = -((f y - lf) / (g y - lg)) by ring]

private lemma monotoneOn_Ioo_of_antitoneOn_neg {f g : ℝ → ℝ} {a b rf rg : ℝ}
    (h1 : AntitoneOn (fun u ↦ (f (-u) - rf) / (g (-u) - rg)) (Ioo (-b) (-a))) :
    MonotoneOn (fun x ↦ (f x - rf) / (g x - rg)) (Ioo a b) := by
  intro x hx y hy hxy
  have h2 := h1 ⟨neg_lt_neg hy.2, neg_lt_neg hy.1⟩ ⟨neg_lt_neg hx.2, neg_lt_neg hx.1⟩
    (neg_le_neg hxy)
  simpa only [neg_neg] using h2

private lemma strictMonoOn_Ioo_of_strictAntiOn_neg {f g : ℝ → ℝ} {a b rf rg : ℝ}
    (h1 : StrictAntiOn (fun u ↦ (f (-u) - rf) / (g (-u) - rg)) (Ioo (-b) (-a))) :
    StrictMonoOn (fun x ↦ (f x - rf) / (g x - rg)) (Ioo a b) := by
  intro x hx y hy hxy
  have h2 := h1 ⟨neg_lt_neg hy.2, neg_lt_neg hy.1⟩ ⟨neg_lt_neg hx.2, neg_lt_neg hx.1⟩
    (neg_lt_neg hxy)
  simpa only [neg_neg] using h2

private lemma monotoneOn_Ico_of_antitoneOn_Ioc_neg {f g : ℝ → ℝ} {a b rf rg : ℝ}
    (h1 : AntitoneOn (fun u ↦ (f (-u) - rf) / (g (-u) - rg)) (Ioc (-b) (-a))) :
    MonotoneOn (fun x ↦ (f x - rf) / (g x - rg)) (Ico a b) := by
  intro x hx y hy hxy
  have h2 := h1 ⟨neg_lt_neg hy.2, neg_le_neg hy.1⟩ ⟨neg_lt_neg hx.2, neg_le_neg hx.1⟩
    (neg_le_neg hxy)
  simpa only [neg_neg] using h2

private lemma strictMonoOn_Ico_of_strictAntiOn_Ioc_neg {f g : ℝ → ℝ} {a b rf rg : ℝ}
    (h1 : StrictAntiOn (fun u ↦ (f (-u) - rf) / (g (-u) - rg)) (Ioc (-b) (-a))) :
    StrictMonoOn (fun x ↦ (f x - rf) / (g x - rg)) (Ico a b) := by
  intro x hx y hy hxy
  have h2 := h1 ⟨neg_lt_neg hy.2, neg_le_neg hy.1⟩ ⟨neg_lt_neg hx.2, neg_le_neg hx.1⟩
    (neg_lt_neg hxy)
  simpa only [neg_neg] using h2

/-- Lemma 2.17 (one-sided limit, increasing): if $f'/g'$ is increasing on $(a, b)$, then
$x \mapsto (f(x) - L_f)/(g(x) - L_g)$ is increasing on $(a, b)$. -/
theorem mlr_monotoneOn_left_Ioo {f f' g g' : ℝ → ℝ} {a b lfa lga : ℝ} (_hab : a < b)
    (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hgg' : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0)
    (hfa : Tendsto f (𝓝[>] a) (𝓝 lfa)) (hga : Tendsto g (𝓝[>] a) (𝓝 lga))
    (hmono : MonotoneOn (fun x ↦ f' x / g' x) (Ioo a b)) :
    MonotoneOn (fun x ↦ (f x - lfa) / (g x - lga)) (Ioo a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioo a b) ?_ ?_ ?_
  · intro x hx
    obtain ⟨_, _, _, _, hd⟩ := mlr_left_aux hff' hgg' hg' hfa hga hx
    exact hd.continuousAt.continuousWithinAt
  · intro x hx
    have hx' : x ∈ Ioo a b := interior_Ioo (a := a) (b := b) ▸ hx
    obtain ⟨_, _, _, _, hd⟩ := mlr_left_aux hff' hgg' hg' hfa hga hx'
    exact hd.differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : x ∈ Ioo a b := interior_Ioo (a := a) (b := b) ▸ hx
    obtain ⟨_, hprod, c, hc, hd⟩ := mlr_left_aux hff' hgg' hg' hfa hga hx'
    rw [hd.deriv]
    have hc_ab : c ∈ Ioo a b := ⟨hc.1, hc.2.trans hx'.2⟩
    exact div_nonneg (mul_nonneg hprod.le (sub_nonneg.2 (hmono hc_ab hx' hc.2.le))) (sq_nonneg _)

/-- Lemma 2.17 (one-sided limit, strictly increasing): if $f'/g'$ is strictly increasing
on $(a, b)$, then $x \mapsto (f(x) - L_f)/(g(x) - L_g)$ is strictly increasing on $(a, b)$. -/
theorem mlr_strictMonoOn_left_Ioo {f f' g g' : ℝ → ℝ} {a b lfa lga : ℝ} (_hab : a < b)
    (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hgg' : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0)
    (hfa : Tendsto f (𝓝[>] a) (𝓝 lfa)) (hga : Tendsto g (𝓝[>] a) (𝓝 lga))
    (hmono : StrictMonoOn (fun x ↦ f' x / g' x) (Ioo a b)) :
    StrictMonoOn (fun x ↦ (f x - lfa) / (g x - lga)) (Ioo a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo a b) ?_ ?_
  · intro x hx
    obtain ⟨_, _, _, _, hd⟩ := mlr_left_aux hff' hgg' hg' hfa hga hx
    exact hd.continuousAt.continuousWithinAt
  · intro x hx
    have hx' : x ∈ Ioo a b := interior_Ioo (a := a) (b := b) ▸ hx
    obtain ⟨hgx_ne, hprod, c, hc, hd⟩ := mlr_left_aux hff' hgg' hg' hfa hga hx'
    rw [hd.deriv]
    have hc_ab : c ∈ Ioo a b := ⟨hc.1, hc.2.trans hx'.2⟩
    exact div_pos (mul_pos hprod (sub_pos.2 (hmono hc_ab hx' hc.2))) (sq_pos_of_ne_zero hgx_ne)

/-- Lemma 2.17 (one-sided limit, decreasing): if $f'/g'$ is decreasing on $(a, b)$, then
$x \mapsto (f(x) - L_f)/(g(x) - L_g)$ is decreasing on $(a, b)$. -/
theorem mlr_antitoneOn_left_Ioo {f f' g g' : ℝ → ℝ} {a b lfa lga : ℝ} (hab : a < b)
    (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hgg' : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0)
    (hfa : Tendsto f (𝓝[>] a) (𝓝 lfa)) (hga : Tendsto g (𝓝[>] a) (𝓝 lga))
    (hanti : AntitoneOn (fun x ↦ f' x / g' x) (Ioo a b)) :
    AntitoneOn (fun x ↦ (f x - lfa) / (g x - lga)) (Ioo a b) :=
  antitoneOn_quot_of_monotoneOn (mlr_monotoneOn_left_Ioo hab
    (fun x hx ↦ (hff' x hx).neg) hgg' hg' hfa.neg hga
    (fun x hx y hy hxy ↦ by simpa [neg_div] using hanti hx hy hxy))

/-- Lemma 2.17 (one-sided limit, strictly decreasing): if $f'/g'$ is strictly decreasing
on $(a, b)$, then $x \mapsto (f(x) - L_f)/(g(x) - L_g)$ is strictly decreasing on $(a, b)$. -/
theorem mlr_strictAntiOn_left_Ioo {f f' g g' : ℝ → ℝ} {a b lfa lga : ℝ} (hab : a < b)
    (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hgg' : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0)
    (hfa : Tendsto f (𝓝[>] a) (𝓝 lfa)) (hga : Tendsto g (𝓝[>] a) (𝓝 lga))
    (hanti : StrictAntiOn (fun x ↦ f' x / g' x) (Ioo a b)) :
    StrictAntiOn (fun x ↦ (f x - lfa) / (g x - lga)) (Ioo a b) :=
  strictAntiOn_quot_of_strictMonoOn (mlr_strictMonoOn_left_Ioo hab
    (fun x hx ↦ (hff' x hx).neg) hgg' hg' hfa.neg hga
    (fun x hx y hy hxy ↦ by simpa [neg_div] using hanti hx hy hxy))

/-- Lemma 2.17 (right-endpoint one-sided limit, increasing): if $f'/g'$ is increasing on
$(a, b)$, then $x \mapsto (f(x) - R_f)/(g(x) - R_g)$ is increasing on $(a, b)$. -/
theorem mlr_monotoneOn_right_Ioo {f f' g g' : ℝ → ℝ} {a b rfb rgb : ℝ} (hab : a < b)
    (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hgg' : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0)
    (hfb : Tendsto f (𝓝[<] b) (𝓝 rfb)) (hgb : Tendsto g (𝓝[<] b) (𝓝 rgb))
    (hmono : MonotoneOn (fun x ↦ f' x / g' x) (Ioo a b)) :
    MonotoneOn (fun x ↦ (f x - rfb) / (g x - rgb)) (Ioo a b) := by
  have hflip : ∀ {u : ℝ}, u ∈ Ioo (-b) (-a) → -u ∈ Ioo a b := fun hu ↦
    ⟨lt_neg.2 hu.2, neg_lt.2 hu.1⟩
  exact monotoneOn_Ioo_of_antitoneOn_neg (mlr_antitoneOn_left_Ioo (neg_lt_neg hab)
    (f := fun u ↦ f (-u)) (f' := fun u ↦ -f' (-u))
    (g := fun u ↦ g (-u)) (g' := fun u ↦ -g' (-u))
    (fun _ hu ↦ hasDerivAt_comp_neg hff' (hflip hu))
    (fun _ hu ↦ hasDerivAt_comp_neg hgg' (hflip hu))
    (fun u hu ↦ neg_ne_zero.2 (hg' (-u) (hflip hu)))
    (hfb.comp tendsto_neg_nhdsGT_neg) (hgb.comp tendsto_neg_nhdsGT_neg)
    (fun u hu v hv huv ↦ by
      simp only [neg_div_neg_eq]
      exact hmono (hflip hv) (hflip hu) (neg_le_neg huv)))

/-- Lemma 2.17 (right-endpoint one-sided limit, strictly increasing): if $f'/g'$ is
strictly increasing on $(a, b)$, then $x \mapsto (f(x) - R_f)/(g(x) - R_g)$ is strictly increasing
on $(a, b)$. -/
theorem mlr_strictMonoOn_right_Ioo {f f' g g' : ℝ → ℝ} {a b rfb rgb : ℝ} (hab : a < b)
    (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hgg' : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0)
    (hfb : Tendsto f (𝓝[<] b) (𝓝 rfb)) (hgb : Tendsto g (𝓝[<] b) (𝓝 rgb))
    (hmono : StrictMonoOn (fun x ↦ f' x / g' x) (Ioo a b)) :
    StrictMonoOn (fun x ↦ (f x - rfb) / (g x - rgb)) (Ioo a b) := by
  have hflip : ∀ {u : ℝ}, u ∈ Ioo (-b) (-a) → -u ∈ Ioo a b := fun hu ↦
    ⟨lt_neg.2 hu.2, neg_lt.2 hu.1⟩
  exact strictMonoOn_Ioo_of_strictAntiOn_neg (mlr_strictAntiOn_left_Ioo (neg_lt_neg hab)
    (f := fun u ↦ f (-u)) (f' := fun u ↦ -f' (-u))
    (g := fun u ↦ g (-u)) (g' := fun u ↦ -g' (-u))
    (fun _ hu ↦ hasDerivAt_comp_neg hff' (hflip hu))
    (fun _ hu ↦ hasDerivAt_comp_neg hgg' (hflip hu))
    (fun u hu ↦ neg_ne_zero.2 (hg' (-u) (hflip hu)))
    (hfb.comp tendsto_neg_nhdsGT_neg) (hgb.comp tendsto_neg_nhdsGT_neg)
    (fun u hu v hv huv ↦ by
      simp only [neg_div_neg_eq]
      exact hmono (hflip hv) (hflip hu) (neg_lt_neg huv)))

/-- Lemma 2.17 (right-endpoint one-sided limit, decreasing): if $f'/g'$ is decreasing on
$(a, b)$, then $x \mapsto (f(x) - R_f)/(g(x) - R_g)$ is decreasing on $(a, b)$. -/
theorem mlr_antitoneOn_right_Ioo {f f' g g' : ℝ → ℝ} {a b rfb rgb : ℝ} (hab : a < b)
    (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hgg' : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0)
    (hfb : Tendsto f (𝓝[<] b) (𝓝 rfb)) (hgb : Tendsto g (𝓝[<] b) (𝓝 rgb))
    (hanti : AntitoneOn (fun x ↦ f' x / g' x) (Ioo a b)) :
    AntitoneOn (fun x ↦ (f x - rfb) / (g x - rgb)) (Ioo a b) :=
  antitoneOn_quot_of_monotoneOn (mlr_monotoneOn_right_Ioo hab
    (fun x hx ↦ (hff' x hx).neg) hgg' hg' hfb.neg hgb
    (fun x hx y hy hxy ↦ by simpa [neg_div] using hanti hx hy hxy))

/-- Lemma 2.17 (right-endpoint one-sided limit, strictly decreasing): if $f'/g'$ is
strictly decreasing on $(a, b)$, then $x \mapsto (f(x) - R_f)/(g(x) - R_g)$ is strictly decreasing
on $(a, b)$. -/
theorem mlr_strictAntiOn_right_Ioo {f f' g g' : ℝ → ℝ} {a b rfb rgb : ℝ} (hab : a < b)
    (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hgg' : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0)
    (hfb : Tendsto f (𝓝[<] b) (𝓝 rfb)) (hgb : Tendsto g (𝓝[<] b) (𝓝 rgb))
    (hanti : StrictAntiOn (fun x ↦ f' x / g' x) (Ioo a b)) :
    StrictAntiOn (fun x ↦ (f x - rfb) / (g x - rgb)) (Ioo a b) :=
  strictAntiOn_quot_of_strictMonoOn (mlr_strictMonoOn_right_Ioo hab
    (fun x hx ↦ (hff' x hx).neg) hgg' hg' hfb.neg hgb
    (fun x hx y hy hxy ↦ by simpa [neg_div] using hanti hx hy hxy))

/-- Lemma 2.17 (left endpoint, increasing): on $[a, b]$ with $f, g$ continuous on $[a, b]$
and differentiable on $(a, b)$, if $f'/g'$ is increasing on $(a, b)$ then
$(f(x) - f(a))/(g(x) - g(a))$ is increasing on $(a, b]$. -/
theorem mlr_monotoneOn_left {f f' g g' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hgg' : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0)
    (hmono : MonotoneOn (fun x ↦ f' x / g' x) (Ioo a b)) :
    MonotoneOn (fun x ↦ (f x - f a) / (g x - g a)) (Ioc a b) := by
  have hIcc_mem : Icc a b ∈ 𝓝[>] a :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Icc_self
  have hfa : Tendsto f (𝓝[>] a) (𝓝 (f a)) :=
    (hfc a (left_mem_Icc.2 hab.le)).mono_left (nhdsWithin_le_of_mem hIcc_mem)
  have hga : Tendsto g (𝓝[>] a) (𝓝 (g a)) :=
    (hgc a (left_mem_Icc.2 hab.le)).mono_left (nhdsWithin_le_of_mem hIcc_mem)
  have h_ioo := mlr_monotoneOn_left_Ioo hab hff' hgg' hg' hfa hga hmono
  have hgb_ne : g b - g a ≠ 0 := by
    intro h0
    obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero hab hgc (sub_eq_zero.1 h0).symm hgg'
    exact hg' c hc hc0
  have hcont_b : Tendsto (fun x ↦ (f x - f a) / (g x - g a)) (𝓝[<] b)
      (𝓝 ((f b - f a) / (g b - g a))) :=
    ((((hfc b (right_mem_Icc.2 hab.le)).sub continuousWithinAt_const).div
      ((hgc b (right_mem_Icc.2 hab.le)).sub continuousWithinAt_const) hgb_ne).mono
        Ioo_subset_Icc_self).mono_left (nhdsWithin_le_of_mem (Ioo_mem_nhdsLT hab))
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hy.2 with hyb_eq | hyb
  · subst hyb_eq
    rcases eq_or_lt_of_le hxy with rfl | hxb
    · exact le_rfl
    · have hx_ioo : x ∈ Ioo a y := ⟨hx.1, hxb⟩
      exact ge_of_tendsto hcont_b (by
        filter_upwards [Ioo_mem_nhdsLT hxb] with t ht
        exact h_ioo hx_ioo ⟨hx.1.trans ht.1, ht.2⟩ ht.1.le)
  · exact h_ioo ⟨hx.1, hxy.trans_lt hyb⟩ ⟨hy.1, hyb⟩ hxy

/-- Lemma 2.17 (left endpoint, strictly increasing). -/
theorem mlr_strictMonoOn_left {f f' g g' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hgg' : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0)
    (hmono : StrictMonoOn (fun x ↦ f' x / g' x) (Ioo a b)) :
    StrictMonoOn (fun x ↦ (f x - f a) / (g x - g a)) (Ioc a b) := by
  have hIcc_mem : Icc a b ∈ 𝓝[>] a :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Icc_self
  have hfa : Tendsto f (𝓝[>] a) (𝓝 (f a)) :=
    (hfc a (left_mem_Icc.2 hab.le)).mono_left (nhdsWithin_le_of_mem hIcc_mem)
  have hga : Tendsto g (𝓝[>] a) (𝓝 (g a)) :=
    (hgc a (left_mem_Icc.2 hab.le)).mono_left (nhdsWithin_le_of_mem hIcc_mem)
  have h_ioo := mlr_strictMonoOn_left_Ioo hab hff' hgg' hg' hfa hga hmono
  have h_mono := mlr_monotoneOn_left hab hfc hgc hff' hgg' hg' hmono.monotoneOn
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hy.2 with hyb_eq | hyb
  · subst hyb_eq
    have hmid : (x + y) / 2 ∈ Ioo a y := ⟨by linarith [hx.1], by linarith⟩
    exact (h_ioo ⟨hx.1, hxy⟩ hmid (by linarith)).trans_le
      (h_mono ⟨hmid.1, hmid.2.le⟩ hy (by linarith))
  · exact h_ioo ⟨hx.1, hxy.trans hyb⟩ ⟨hy.1, hyb⟩ hxy

/-- Lemma 2.17 (left endpoint, decreasing). -/
theorem mlr_antitoneOn_left {f f' g g' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hgg' : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0)
    (hanti : AntitoneOn (fun x ↦ f' x / g' x) (Ioo a b)) :
    AntitoneOn (fun x ↦ (f x - f a) / (g x - g a)) (Ioc a b) :=
  antitoneOn_quot_of_monotoneOn (mlr_monotoneOn_left hab hfc.neg hgc
    (fun x hx ↦ (hff' x hx).neg) hgg' hg'
    (fun x hx y hy hxy ↦ by simpa [neg_div] using hanti hx hy hxy))

/-- Lemma 2.17 (left endpoint, strictly decreasing). -/
theorem mlr_strictAntiOn_left {f f' g g' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hgg' : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0)
    (hanti : StrictAntiOn (fun x ↦ f' x / g' x) (Ioo a b)) :
    StrictAntiOn (fun x ↦ (f x - f a) / (g x - g a)) (Ioc a b) :=
  strictAntiOn_quot_of_strictMonoOn (mlr_strictMonoOn_left hab hfc.neg hgc
    (fun x hx ↦ (hff' x hx).neg) hgg' hg'
    (fun x hx y hy hxy ↦ by simpa [neg_div] using hanti hx hy hxy))

/-- Lemma 2.17 (right endpoint, increasing): on $[a, b]$ with $f, g$ continuous on $[a, b]$
and differentiable on $(a, b)$, if $f'/g'$ is increasing on $(a, b)$ then
$(f(x) - f(b))/(g(x) - g(b))$ is increasing on $[a, b)$. -/
theorem mlr_monotoneOn_right {f f' g g' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hgg' : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0)
    (hmono : MonotoneOn (fun x ↦ f' x / g' x) (Ioo a b)) :
    MonotoneOn (fun x ↦ (f x - f b) / (g x - g b)) (Ico a b) := by
  have hflip_cc : ∀ {u : ℝ}, u ∈ Icc (-b) (-a) → -u ∈ Icc a b := fun hu ↦
    ⟨le_neg.1 hu.2, neg_le.1 hu.1⟩
  have hflip_oo : ∀ {u : ℝ}, u ∈ Ioo (-b) (-a) → -u ∈ Ioo a b := fun hu ↦
    ⟨lt_neg.2 hu.2, neg_lt.2 hu.1⟩
  exact monotoneOn_Ico_of_antitoneOn_Ioc_neg (by
    simpa only [neg_neg] using mlr_antitoneOn_left (neg_lt_neg hab)
      (f := fun u ↦ f (-u)) (f' := fun u ↦ -f' (-u))
      (g := fun u ↦ g (-u)) (g' := fun u ↦ -g' (-u))
      (hfc.comp continuous_neg.continuousOn fun _ hu ↦ hflip_cc hu)
      (hgc.comp continuous_neg.continuousOn fun _ hu ↦ hflip_cc hu)
      (fun _ hu ↦ hasDerivAt_comp_neg hff' (hflip_oo hu))
      (fun _ hu ↦ hasDerivAt_comp_neg hgg' (hflip_oo hu))
      (fun u hu ↦ neg_ne_zero.2 (hg' (-u) (hflip_oo hu)))
      (fun u hu v hv huv ↦ by
        simp only [neg_div_neg_eq]
        exact hmono (hflip_oo hv) (hflip_oo hu) (neg_le_neg huv)))

/-- Lemma 2.17 (right endpoint, strictly increasing). -/
theorem mlr_strictMonoOn_right {f f' g g' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hgg' : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0)
    (hmono : StrictMonoOn (fun x ↦ f' x / g' x) (Ioo a b)) :
    StrictMonoOn (fun x ↦ (f x - f b) / (g x - g b)) (Ico a b) := by
  have hflip_cc : ∀ {u : ℝ}, u ∈ Icc (-b) (-a) → -u ∈ Icc a b := fun hu ↦
    ⟨le_neg.1 hu.2, neg_le.1 hu.1⟩
  have hflip_oo : ∀ {u : ℝ}, u ∈ Ioo (-b) (-a) → -u ∈ Ioo a b := fun hu ↦
    ⟨lt_neg.2 hu.2, neg_lt.2 hu.1⟩
  exact strictMonoOn_Ico_of_strictAntiOn_Ioc_neg (by
    simpa only [neg_neg] using mlr_strictAntiOn_left (neg_lt_neg hab)
      (f := fun u ↦ f (-u)) (f' := fun u ↦ -f' (-u))
      (g := fun u ↦ g (-u)) (g' := fun u ↦ -g' (-u))
      (hfc.comp continuous_neg.continuousOn fun _ hu ↦ hflip_cc hu)
      (hgc.comp continuous_neg.continuousOn fun _ hu ↦ hflip_cc hu)
      (fun _ hu ↦ hasDerivAt_comp_neg hff' (hflip_oo hu))
      (fun _ hu ↦ hasDerivAt_comp_neg hgg' (hflip_oo hu))
      (fun u hu ↦ neg_ne_zero.2 (hg' (-u) (hflip_oo hu)))
      (fun u hu v hv huv ↦ by
        simp only [neg_div_neg_eq]
        exact hmono (hflip_oo hv) (hflip_oo hu) (neg_lt_neg huv)))

/-- Lemma 2.17 (right endpoint, decreasing). -/
theorem mlr_antitoneOn_right {f f' g g' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hgg' : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0)
    (hanti : AntitoneOn (fun x ↦ f' x / g' x) (Ioo a b)) :
    AntitoneOn (fun x ↦ (f x - f b) / (g x - g b)) (Ico a b) :=
  antitoneOn_quot_of_monotoneOn (mlr_monotoneOn_right hab hfc.neg hgc
    (fun x hx ↦ (hff' x hx).neg) hgg' hg'
    (fun x hx y hy hxy ↦ by simpa [neg_div] using hanti hx hy hxy))

/-- Lemma 2.17 (right endpoint, strictly decreasing). -/
theorem mlr_strictAntiOn_right {f f' g g' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hgg' : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0)
    (hanti : StrictAntiOn (fun x ↦ f' x / g' x) (Ioo a b)) :
    StrictAntiOn (fun x ↦ (f x - f b) / (g x - g b)) (Ico a b) :=
  strictAntiOn_quot_of_strictMonoOn (mlr_strictMonoOn_right hab hfc.neg hgc
    (fun x hx ↦ (hff' x hx).neg) hgg' hg'
    (fun x hx y hy hxy ↦ by simpa [neg_div] using hanti hx hy hxy))

end Papers.arxiv_1111_3812
