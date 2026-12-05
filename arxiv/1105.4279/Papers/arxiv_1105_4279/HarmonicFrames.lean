module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dustin G. Mixon, Waheed U. Bajwa, Robert
   Calderbank, "Frame Coherence and Sparse Signal Processing", arXiv:1105.4279 (v1),
   https://arxiv.org/abs/1105.4279, DOI: https://doi.org/10.1109/ISIT.2011.6034214. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PaperLib.Probability.Concentration.Bennett
public import Papers.arxiv_1105_4279.Defs

/-!
# Section II-B: Random Harmonic Frames (`arXiv:1105.4279v1`, lines 573–590)

This module formalizes Section II-B ("Random harmonic frames") of Dustin G. Mixon, Waheed U. Bajwa,
and Robert Calderbank, *"Frame Coherence and Sparse Signal Processing"*, Proc. IEEE Int. Symp.
Information Theory (ISIT), 2011, pp. 663–667 (`arXiv:1105.4279v1`).

## Main declarations

* `Papers.«arxiv-1105.4279».dftEntry`, `Papers.«arxiv-1105.4279».dftMatrix`: the `N × N`
  non-normalized discrete Fourier transform matrix `U_{k, l} = exp(2 π i k l / N)` (line 580).
* `Papers.«arxiv-1105.4279».harmonicFrame`: the column-normalized `|𝓜| × N` harmonic subframe
  matrix obtained by selecting the rows `𝓜 : Finset (Fin N)` of `dftMatrix N` (lines 581–582).
* `Papers.«arxiv-1105.4279».isUnitNormFrame_harmonicFrame`,
  `Papers.«arxiv-1105.4279».isTightFrameWith_harmonicFrame`,
  `Papers.«arxiv-1105.4279».spectralNorm_sq_harmonicFrame`: every nonempty harmonic subframe is a
  unit norm tight frame with `‖F‖₂² = N / |𝓜|` (line 583).
* `Papers.«arxiv-1105.4279».averageCoherence_harmonicFrame_le`: deterministic average coherence
  bound `ν_F ≤ μ_F / √|𝓜|` whenever `1 ≤ |𝓜|` and `2 |𝓜| ≤ N`.
* `Papers.«arxiv-1105.4279».bernoulliRowSubset`: random row subset `𝓜 = {k : B_k = true}` under
  independent Bernoulli(`M / N`) indicators (line 581).
* `Papers.«arxiv-1105.4279».geometry_of_random_harmonic_frames`: **Theorem 3 (Geometry of random
  harmonic frames, lines 578–590)**.
-/

public section

namespace Papers.arxiv_1105_4279

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator ComplexOrder

/-! ### Part 1: Non-Normalized DFT Matrix and Deterministic Geometry of Harmonic Subframes -/

/-- Entry `U_{k, l} = exp(2 π i k l / N)` of the `N × N` non-normalized DFT matrix
(Section II-B, line 580). -/
noncomputable def dftEntry (N : ℕ) (k l : Fin N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) * (l.1 : ℂ) / (N : ℂ))

theorem dftEntry_def (N : ℕ) (k l : Fin N) :
    dftEntry N k l =
      Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) * (l.1 : ℂ) / (N : ℂ)) := by rfl

/-- The `N × N` non-normalized discrete Fourier transform matrix (Section II-B, line 580). -/
noncomputable def dftMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  fun k l ↦ dftEntry N k l

theorem dftMatrix_def (N : ℕ) : dftMatrix N = fun k l ↦ dftEntry N k l := by rfl

@[simp]
theorem dftMatrix_apply (N : ℕ) (k l : Fin N) : dftMatrix N k l = dftEntry N k l := by rfl

theorem dftEntry_symm (N : ℕ) (k l : Fin N) : dftEntry N k l = dftEntry N l k := by
  rw [dftEntry_def, dftEntry_def]; congr 1; ring

theorem dftEntry_eq_exp_ofReal_mul_I (N : ℕ) (k l : Fin N) :
    dftEntry N k l =
      Complex.exp (((2 * Real.pi * (k.1 : ℝ) * (l.1 : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
  rw [dftEntry_def]; congr 1; push_cast; ring

theorem norm_dftEntry (N : ℕ) (k l : Fin N) : ‖dftEntry N k l‖ = 1 := by
  rw [dftEntry_eq_exp_ofReal_mul_I]; exact Complex.norm_exp_ofReal_mul_I _

theorem star_dftEntry (N : ℕ) (k l : Fin N) :
    star (dftEntry N k l) =
      Complex.exp (-(2 * Real.pi * Complex.I * (k.1 : ℂ) * (l.1 : ℂ) / (N : ℂ))) := by
  rw [dftEntry_eq_exp_ofReal_mul_I]
  change (starRingEnd ℂ) (Complex.exp _) = _
  rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]; push_cast; ring

theorem dftEntry_mul_star_dftEntry_row (N : ℕ) (k k' l : Fin N) :
    dftEntry N k l * star (dftEntry N k' l) =
      Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) - (k'.1 : ℂ)) * (l.1 : ℂ) / (N : ℂ)) := by
  rw [dftEntry_def, star_dftEntry, ← Complex.exp_add]; congr 1; ring

theorem dftEntry_star_mul_dftEntry_col (N : ℕ) (k l l' : Fin N) :
    star (dftEntry N k l) * dftEntry N k l' =
      Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) * ((l'.1 : ℂ) - (l.1 : ℂ)) / (N : ℂ)) := by
  rw [star_dftEntry, dftEntry_def, ← Complex.exp_add]; congr 1; ring

/-- Row orthogonality of the non-normalized DFT matrix:
`∑_{l : Fin N} U_{k, l} conj(U_{k', l}) = N` if `k = k'` and `0` otherwise. -/
theorem sum_dftEntry_mul_star_row (N : ℕ) (k k' : Fin N) :
    ∑ l : Fin N, dftEntry N k l * star (dftEntry N k' l) =
      if k = k' then (N : ℂ) else 0 := by
  split_ifs with hkk'
  · subst hkk'
    have h1 (l : Fin N) : dftEntry N k l * star (dftEntry N k l) = 1 := by
      rw [dftEntry_mul_star_dftEntry_row]; simp
    simp_rw [h1]; simp
  · set r : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) - (k'.1 : ℂ)) / (N : ℂ))
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.pos.ne'
    have hterm (l : Fin N) : dftEntry N k l * star (dftEntry N k' l) = r ^ l.1 := by
      rw [dftEntry_mul_star_dftEntry_row, ← Complex.exp_nat_mul]; congr 1; ring
    have hr_ne : r ≠ 1 := by
      intro hr1
      rcases Complex.exp_eq_one_iff.mp hr1 with ⟨n, hn⟩
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : ((k.1 : ℂ) - (k'.1 : ℂ)) / (N : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc 2 * Real.pi * Complex.I * (((k.1 : ℂ) - (k'.1 : ℂ)) / (N : ℂ))
              = 2 * Real.pi * Complex.I * ((k.1 : ℂ) - (k'.1 : ℂ)) / (N : ℂ) := by ring
          _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
          _ = 2 * Real.pi * Complex.I * (n : ℂ) := by ring
      have hmulZ : (k.1 : ℤ) - (k'.1 : ℤ) = n * (N : ℤ) := by
        exact_mod_cast (div_eq_iff hN_ne).mp hdiv
      have hk_lt : (k.1 : ℤ) < (N : ℤ) := by exact_mod_cast k.isLt
      have hk'_lt : (k'.1 : ℤ) < (N : ℤ) := by exact_mod_cast k'.isLt
      have hne_val : (k.1 : ℤ) ≠ (k'.1 : ℤ) := fun heq ↦ hkk' (Fin.ext (by exact_mod_cast heq))
      rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
      · nlinarith
      · exact hne_val (by linarith)
      · nlinarith
    have hr_pow : r ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (2 * Real.pi * Complex.I * ((k.1 : ℂ) - (k'.1 : ℂ)) / (N : ℂ)) =
          (((k.1 : ℤ) - (k'.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hN_ne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I ((k.1 : ℤ) - (k'.1 : ℤ))
    calc ∑ l : Fin N, dftEntry N k l * star (dftEntry N k' l)
          = ∑ l : Fin N, r ^ l.1 := Finset.sum_congr rfl fun l _ ↦ hterm l
      _ = ∑ l ∈ Finset.range N, r ^ l := Fin.sum_univ_eq_sum_range (fun l ↦ r ^ l) N
      _ = (r ^ N - 1) / (r - 1) := geom_sum_eq hr_ne N
      _ = 0 := by rw [hr_pow, sub_self, zero_div]

/-- Column sum along row `k` of the DFT matrix:
`∑_{l' : Fin N} conj(U_{k, l}) U_{k, l'} = N` if `k = 0` and `0` otherwise. -/
theorem sum_star_dftEntry_mul_col (N : ℕ) (k l : Fin N) :
    ∑ l' : Fin N, star (dftEntry N k l) * dftEntry N k l' =
      if k.1 = 0 then (N : ℂ) else 0 := by
  have hk0_entry (l' : Fin N) : dftEntry N ⟨0, k.pos⟩ l' = 1 := by rw [dftEntry_def]; simp
  have hrow : ∑ l' : Fin N, dftEntry N k l' = if k.1 = 0 then (N : ℂ) else 0 := by
    have h1 := sum_dftEntry_mul_star_row N k ⟨0, k.pos⟩
    have hcongr : ∑ l' : Fin N, dftEntry N k l' * star (dftEntry N ⟨0, k.pos⟩ l') =
        ∑ l' : Fin N, dftEntry N k l' :=
      Finset.sum_congr rfl fun l' _ ↦ by rw [hk0_entry l', star_one, mul_one]
    rw [hcongr] at h1
    simpa [Fin.ext_iff] using h1
  rw [← Finset.mul_sum, hrow]
  split_ifs with hk0
  · have hkl : dftEntry N k l = 1 := by rw [dftEntry_def, hk0]; simp
    rw [hkl, star_one, one_mul]
  · simp

/-- Column orthogonality of the non-normalized DFT matrix:
`∑_{k : Fin N} conj(U_{k, l}) U_{k, l'} = N` if `l = l'` and `0` otherwise. -/
theorem sum_star_dftEntry_mul_dftEntry_rows (N : ℕ) (l l' : Fin N) :
    ∑ k : Fin N, star (dftEntry N k l) * dftEntry N k l' =
      if l = l' then (N : ℂ) else 0 := by
  have hcongr : ∑ k : Fin N, star (dftEntry N k l) * dftEntry N k l' =
      ∑ k : Fin N, dftEntry N l' k * star (dftEntry N l k) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [dftEntry_symm N k l, dftEntry_symm N k l', mul_comm]
  rw [hcongr, sum_dftEntry_mul_star_row]
  by_cases h : l = l' <;> simp [h, eq_comm]

/-- The column-normalized `|𝓜| × N` harmonic frame matrix obtained by selecting the rows
`𝓜 : Finset (Fin N)` of `dftMatrix N` and dividing each entry by `√|𝓜|` (Section II-B,
lines 581–582). -/
noncomputable def harmonicFrame {N : ℕ} (𝓜 : Finset (Fin N)) : Matrix 𝓜 (Fin N) ℂ :=
  fun k l ↦ ((Real.sqrt (𝓜.card : ℝ) : ℂ))⁻¹ * dftEntry N k.1 l

theorem harmonicFrame_def {N : ℕ} (𝓜 : Finset (Fin N)) :
    harmonicFrame 𝓜 =
      fun k l ↦ ((Real.sqrt (𝓜.card : ℝ) : ℂ))⁻¹ * dftEntry N k.1 l := by rfl

@[simp]
theorem harmonicFrame_apply {N : ℕ} (𝓜 : Finset (Fin N)) (k : 𝓜) (l : Fin N) :
    harmonicFrame 𝓜 k l = ((Real.sqrt (𝓜.card : ℝ) : ℂ))⁻¹ * dftEntry N k.1 l := by rfl

private lemma inv_sqrt_card_mul_self (m : ℕ) :
    ((Real.sqrt (m : ℝ) : ℂ))⁻¹ * ((Real.sqrt (m : ℝ) : ℂ))⁻¹ = (m : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast]

private lemma star_inv_sqrt_card (m : ℕ) :
    star (((Real.sqrt (m : ℝ) : ℂ))⁻¹) = ((Real.sqrt (m : ℝ) : ℂ))⁻¹ := by
  change (starRingEnd ℂ) _ = _
  rw [map_inv₀, Complex.conj_ofReal]

theorem inner_frameCol_harmonicFrame {N : ℕ} (𝓜 : Finset (Fin N)) (l l' : Fin N) :
    ⟪frameCol (harmonicFrame 𝓜) l, frameCol (harmonicFrame 𝓜) l'⟫_ℂ =
      (𝓜.card : ℂ)⁻¹ * ∑ k : 𝓜, star (dftEntry N k.1 l) * dftEntry N k.1 l' := by
  rw [inner_frameCol, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [harmonicFrame_apply, harmonicFrame_apply, star_mul, star_inv_sqrt_card,
    ← inv_sqrt_card_mul_self]
  ring

/-- Every nonempty harmonic subframe has unit-norm columns (Theorem 3, line 583). -/
theorem isUnitNormFrame_harmonicFrame {N : ℕ} {𝓜 : Finset (Fin N)} (h𝓜 : 𝓜.Nonempty) :
    IsUnitNormFrame (harmonicFrame 𝓜) := by
  rw [isUnitNormFrame_iff]
  intro l
  have hcard_pos : (0 : ℝ) < (𝓜.card : ℝ) := Nat.cast_pos.mpr h𝓜.card_pos
  have hsq : ‖frameCol (harmonicFrame 𝓜) l‖ ^ 2 = 1 := by
    rw [norm_frameCol_sq]
    have hterm (k : 𝓜) : ‖harmonicFrame 𝓜 k l‖ ^ 2 = (𝓜.card : ℝ)⁻¹ := by
      rw [harmonicFrame_apply, norm_mul, norm_dftEntry, mul_one, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hcard_pos.le]
    simp_rw [hterm]
    simp [mul_inv_cancel₀ hcard_pos.ne']
  nlinarith [norm_nonneg (frameCol (harmonicFrame 𝓜) l)]

/-- Gram identity `F Fᴴ = (N / |𝓜|) I` for any harmonic subframe `F = harmonicFrame 𝓜`. -/
theorem harmonicFrame_mul_conjTranspose {N : ℕ} (𝓜 : Finset (Fin N)) :
    harmonicFrame 𝓜 * (harmonicFrame 𝓜)ᴴ =
      (((N : ℝ) / (𝓜.card : ℝ) : ℝ) : ℂ) • (1 : Matrix 𝓜 𝓜 ℂ) := by
  ext k k'
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  have hsum :
      ∑ l : Fin N, harmonicFrame 𝓜 k l * (harmonicFrame 𝓜)ᴴ l k' =
        (𝓜.card : ℂ)⁻¹ * ∑ l : Fin N, dftEntry N k.1 l * star (dftEntry N k'.1 l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.conjTranspose_apply, harmonicFrame_apply, harmonicFrame_apply, star_mul,
      star_inv_sqrt_card, ← inv_sqrt_card_mul_self]
    ring
  rw [hsum, sum_dftEntry_mul_star_row]
  by_cases h : k = k'
  · subst h; simp [div_eq_inv_mul]
  · have hval : k.1 ≠ k'.1 := fun h1 ↦ h (Subtype.ext h1)
    simp [h, hval]

/-- Every nonempty harmonic subframe is a tight frame with frame bound `N / |𝓜|`
(Theorem 3, line 583). -/
theorem isTightFrameWith_harmonicFrame {N : ℕ} {𝓜 : Finset (Fin N)} (h𝓜 : 𝓜.Nonempty) :
    IsTightFrameWith (harmonicFrame 𝓜) ((N : ℝ) / (𝓜.card : ℝ)) := by
  rcases h𝓜 with ⟨k0, hk0⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr k0.pos
  have hM_pos : (0 : ℝ) < (𝓜.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨k0, hk0⟩)
  exact isTightFrameWith_of_mul_conjTranspose_eq_smul_one
    (div_pos hN_pos hM_pos) (harmonicFrame_mul_conjTranspose 𝓜)

/-- Every nonempty harmonic subframe is a tight frame (Theorem 3, line 583). -/
theorem isTightFrame_harmonicFrame {N : ℕ} {𝓜 : Finset (Fin N)} (h𝓜 : 𝓜.Nonempty) :
    IsTightFrame (harmonicFrame 𝓜) :=
  isTightFrame_iff.mpr ⟨(N : ℝ) / (𝓜.card : ℝ), isTightFrameWith_harmonicFrame h𝓜⟩

/-- Spectral norm squared of a nonempty harmonic subframe: `‖F‖₂² = N / |𝓜|`
(Theorem 3, line 583). -/
theorem spectralNorm_sq_harmonicFrame {N : ℕ} {𝓜 : Finset (Fin N)} (h𝓜 : 𝓜.Nonempty) :
    spectralNorm (harmonicFrame 𝓜) ^ 2 = (N : ℝ) / (𝓜.card : ℝ) := by
  have : Nonempty 𝓜 := h𝓜.to_subtype
  exact spectralNorm_sq_of_mul_conjTranspose_eq_smul_one
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (harmonicFrame_mul_conjTranspose 𝓜)

/-- Exact formula for the off-diagonal inner-product sum of any column of a nonempty harmonic
subframe: `‖∑_{l' ≠ l} ⟨f_l, f_{l'}⟩‖ = |N / |𝓜| - 1|` if row `0 ∈ 𝓜` and `1` otherwise. -/
theorem norm_sum_inner_erase_harmonicFrame {N : ℕ} {𝓜 : Finset (Fin N)} (h𝓜 : 𝓜.Nonempty)
    (l : Fin N) :
    ‖∑ l' ∈ Finset.univ.erase l,
        ⟪frameCol (harmonicFrame 𝓜) l, frameCol (harmonicFrame 𝓜) l'⟫_ℂ‖ =
      if (∃ k ∈ 𝓜, k.1 = 0) then |(N : ℝ) / (𝓜.card : ℝ) - 1| else 1 := by
  have htotal :
      ∑ l' : Fin N, ⟪frameCol (harmonicFrame 𝓜) l, frameCol (harmonicFrame 𝓜) l'⟫_ℂ =
        if (∃ k ∈ 𝓜, k.1 = 0) then ((N : ℝ) / (𝓜.card : ℝ) : ℂ) else 0 := by
    simp_rw [inner_frameCol_harmonicFrame]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [sum_star_dftEntry_mul_col]
    split_ifs with h0
    · rcases h0 with ⟨k0, hk0_mem, hk0_val⟩
      have hsum_single : ∑ k : 𝓜, (if k.1.1 = 0 then (N : ℂ) else 0) = (N : ℂ) := by
        rw [Finset.sum_eq_single ⟨k0, hk0_mem⟩]
        · simp [hk0_val]
        · intro k _ hne
          have hne_val : k.1.1 ≠ 0 := fun hk_zero ↦
            hne (Subtype.ext (Fin.ext (hk_zero.trans hk0_val.symm)))
          simp [hne_val]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum_single]; push_cast; rw [div_eq_inv_mul]
    · have hsum_zero : ∑ k : 𝓜, (if k.1.1 = 0 then (N : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          have hne_val : k.1.1 ≠ 0 := fun hk_zero ↦ h0 ⟨k.1, k.2, hk_zero⟩
          simp [hne_val]
      rw [hsum_zero, mul_zero]
  have herase :
      ∑ l' ∈ Finset.univ.erase l,
        ⟪frameCol (harmonicFrame 𝓜) l, frameCol (harmonicFrame 𝓜) l'⟫_ℂ =
        (∑ l' : Fin N, ⟪frameCol (harmonicFrame 𝓜) l, frameCol (harmonicFrame 𝓜) l'⟫_ℂ) - 1 := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun l' ↦ ⟪frameCol (harmonicFrame 𝓜) l, frameCol (harmonicFrame 𝓜) l'⟫_ℂ)
      (Finset.mem_univ l)
    rw [(isUnitNormFrame_harmonicFrame h𝓜).inner_self l] at hsplit
    exact eq_sub_of_add_eq' hsplit
  rw [herase, htotal]
  split_ifs with h0
  · have hcast : ((N : ℝ) / (𝓜.card : ℝ) : ℂ) - 1 = ((((N : ℝ) / (𝓜.card : ℝ) - 1 : ℝ)) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  · simp

/-- Deterministic upper bound `ν_F ≤ (N - |𝓜|) / (|𝓜| (N - 1))` for a harmonic subframe with
`1 ≤ |𝓜|` and `2 |𝓜| ≤ N`. -/
theorem averageCoherence_harmonicFrame_le_frac {N : ℕ} {𝓜 : Finset (Fin N)}
    (h𝓜 : 1 ≤ 𝓜.card) (h2M : 2 * 𝓜.card ≤ N) :
    averageCoherence (harmonicFrame 𝓜) ≤
      ((N : ℝ) - (𝓜.card : ℝ)) / ((𝓜.card : ℝ) * ((N : ℝ) - 1)) := by
  have h𝓜_ne : 𝓜.Nonempty := Finset.card_pos.mp (by omega)
  have hN_gt : 1 < Fintype.card (Fin N) := by simp only [Fintype.card_fin]; omega
  have hM_pos : (0 : ℝ) < (𝓜.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    linarith
  have h2M_real : 2 * (𝓜.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2M
  have hfrac_nonneg : 0 ≤ ((N : ℝ) - (𝓜.card : ℝ)) / ((𝓜.card : ℝ) * ((N : ℝ) - 1)) :=
    div_nonneg (by linarith) (by positivity)
  rw [averageCoherence_le_iff hN_gt hfrac_nonneg]
  intro l
  rw [norm_sum_inner_erase_harmonicFrame h𝓜_ne l]
  have htarget :
      ((Fintype.card (Fin N) : ℝ) - 1) *
          (((N : ℝ) - (𝓜.card : ℝ)) / ((𝓜.card : ℝ) * ((N : ℝ) - 1))) =
        (N : ℝ) / (𝓜.card : ℝ) - 1 := by
    simp only [Fintype.card_fin]; field_simp [hM_pos.ne', hN1_pos.ne']
  rw [htarget]
  have hge1 : 1 ≤ (N : ℝ) / (𝓜.card : ℝ) - 1 := by
    rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hM_pos]; linarith
  split_ifs
  · rw [abs_of_nonneg (by linarith)]
  · exact hge1

/-- **Deterministic Theorem 3(ii) bound**: whenever `1 ≤ |𝓜|` and `2 |𝓜| ≤ N`, the harmonic
subframe `F = harmonicFrame 𝓜` satisfies `ν_F ≤ μ_F / √|𝓜|`. -/
theorem averageCoherence_harmonicFrame_le {N : ℕ} {𝓜 : Finset (Fin N)}
    (h𝓜 : 1 ≤ 𝓜.card) (h2M : 2 * 𝓜.card ≤ N) :
    averageCoherence (harmonicFrame 𝓜) ≤
      worstCaseCoherence (harmonicFrame 𝓜) / Real.sqrt (𝓜.card : ℝ) := by
  have h𝓜_ne : 𝓜.Nonempty := Finset.card_pos.mp (by omega)
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hM_pos : (0 : ℝ) < (𝓜.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    linarith
  have hM_le_N : (𝓜.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 𝓜.card ≤ N by omega)
  have h1_le_M : (1 : ℝ) ≤ (𝓜.card : ℝ) := by exact_mod_cast h𝓜
  set a : ℝ := ((N : ℝ) - (𝓜.card : ℝ)) / ((N : ℝ) - 1)
  have ha_nonneg : 0 ≤ a := div_nonneg (by linarith) hN1_pos.le
  have ha_le_one : a ≤ 1 := (div_le_one hN1_pos).mpr (by linarith)
  have ha_le_sqrt : a ≤ Real.sqrt a := by
    calc a = Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt ha_nonneg).symm
      _ ≤ 1 * Real.sqrt a :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr ha_le_one) (Real.sqrt_nonneg _)
      _ = Real.sqrt a := one_mul _
  have hwelch := welch_bound (isUnitNormFrame_harmonicFrame h𝓜_ne)
  simp only [Fintype.card_fin, Fintype.card_coe] at hwelch
  have hfrac_eq :
      ((N : ℝ) - (𝓜.card : ℝ)) / ((𝓜.card : ℝ) * ((N : ℝ) - 1)) = a / (𝓜.card : ℝ) := by
    dsimp [a]; rw [div_div, mul_comm]
  have hwelch_eq :
      Real.sqrt (((N : ℝ) - (𝓜.card : ℝ)) / ((𝓜.card : ℝ) * ((N : ℝ) - 1))) /
          Real.sqrt (𝓜.card : ℝ) = Real.sqrt a / (𝓜.card : ℝ) := by
    rw [hfrac_eq, Real.sqrt_div ha_nonneg, div_div, Real.mul_self_sqrt hM_pos.le]
  calc averageCoherence (harmonicFrame 𝓜)
        ≤ ((N : ℝ) - (𝓜.card : ℝ)) / ((𝓜.card : ℝ) * ((N : ℝ) - 1)) :=
          averageCoherence_harmonicFrame_le_frac h𝓜 h2M
    _ = a / (𝓜.card : ℝ) := hfrac_eq
    _ ≤ Real.sqrt a / (𝓜.card : ℝ) := div_le_div_of_nonneg_right ha_le_sqrt hM_pos.le
    _ = Real.sqrt (((N : ℝ) - (𝓜.card : ℝ)) / ((𝓜.card : ℝ) * ((N : ℝ) - 1))) /
          Real.sqrt (𝓜.card : ℝ) := hwelch_eq.symm
    _ ≤ worstCaseCoherence (harmonicFrame 𝓜) / Real.sqrt (𝓜.card : ℝ) :=
          div_le_div_of_nonneg_right hwelch (Real.sqrt_nonneg _)

/-! ### Part 2: Bernoulli Row Selection, Bernstein Concentration, and Theorem 3 -/

/-- The random row subset `𝓜(ω) = {k : B_k(ω) = true}` induced by Boolean indicators
`B : Fin N → Ω → Bool` (Section II-B, line 581). -/
def bernoulliRowSubset {Ω : Type*} {N : ℕ} (B : Fin N → Ω → Bool) (ω : Ω) : Finset (Fin N) :=
  Finset.univ.filter fun k ↦ B k ω = true

theorem bernoulliRowSubset_def {Ω : Type*} {N : ℕ} (B : Fin N → Ω → Bool) (ω : Ω) :
    bernoulliRowSubset B ω = Finset.univ.filter fun k ↦ B k ω = true := by rfl

@[simp]
theorem mem_bernoulliRowSubset_iff {Ω : Type*} {N : ℕ} {B : Fin N → Ω → Bool} {ω : Ω}
    {k : Fin N} :
    k ∈ bernoulliRowSubset B ω ↔ B k ω = true := by
  simp [bernoulliRowSubset]

theorem card_bernoulliRowSubset_eq_sum {Ω : Type*} {N : ℕ} (B : Fin N → Ω → Bool) (ω : Ω) :
    ((bernoulliRowSubset B ω).card : ℝ) =
      ∑ k : Fin N, if B k ω = true then (1 : ℝ) else 0 := by
  rw [bernoulliRowSubset_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

private lemma integral_bool_indicator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Bool} (hf : Measurable f) :
    ∫ ω, (if f ω = true then (1 : ℝ) else 0) ∂μ = μ.real {ω | f ω = true} := by
  have hmeas : MeasurableSet {ω | f ω = true} := hf (measurableSet_singleton true)
  have hfun : (fun ω ↦ if f ω = true then (1 : ℝ) else 0) =
      Set.indicator {ω | f ω = true} (fun _ ↦ (1 : ℝ)) := by ext ω; simp [Set.indicator]
  rw [hfun, integral_indicator_const _ hmeas, smul_eq_mul, mul_one]

private lemma integrable_bool_indicator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → Bool} (hf : Measurable f) :
    Integrable (fun ω ↦ if f ω = true then (1 : ℝ) else 0) μ := by
  have hmeas : Measurable (fun ω ↦ if f ω = true then (1 : ℝ) else 0) :=
    (measurable_of_finite (fun b : Bool ↦ if b = true then (1 : ℝ) else 0)).comp hf
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
  filter_upwards with ω
  split_ifs <;> simp

/-- Two-sided Bernstein concentration inequality for weighted sums of centered independent
Bernoulli(`M / N`) indicators with weights `|a_k| ≤ 1`. -/
theorem measureReal_abs_sum_weighted_bernoulli_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N M : ℕ} (hM_pos : 0 < M) (hMN : M < N)
    (B : Fin N → Ω → Bool) (hB_meas : ∀ k : Fin N, Measurable (B k))
    (hB_indep : iIndepFun B μ)
    (hB_prob : ∀ k : Fin N, μ.real {ω | B k ω = true} = (M : ℝ) / (N : ℝ))
    (a : Fin N → ℝ) (ha : ∀ k : Fin N, |a k| ≤ 1) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ |∑ k : Fin N,
        ((if B k ω = true then (1 : ℝ) else 0) - (M : ℝ) / (N : ℝ)) * a k|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ((M : ℝ) * ((N : ℝ) - (M : ℝ)) / (N : ℝ) + t / 3))) := by
  set p : ℝ := (M : ℝ) / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := div_pos (Nat.cast_pos.mpr hM_pos) hN_pos
  have hp_lt_one : p < 1 := (div_lt_one hN_pos).mpr (Nat.cast_lt.mpr hMN)
  set X : Fin N → Ω → ℝ := fun k ω ↦ ((if B k ω = true then (1 : ℝ) else 0) - p) * a k
  have hX_indep : iIndepFun X μ :=
    hB_indep.comp (fun k b ↦ ((if b = true then (1 : ℝ) else 0) - p) * a k)
      (fun _ ↦ measurable_of_finite _)
  have hX_meas : ∀ k ∈ (Finset.univ : Finset (Fin N)), AEMeasurable (X k) μ := fun k _ ↦
    ((measurable_of_finite (fun b : Bool ↦ ((if b = true then (1 : ℝ) else 0) - p) * a k)).comp
      (hB_meas k)).aemeasurable
  have hX_mean : ∀ k ∈ (Finset.univ : Finset (Fin N)), μ[X k] = 0 := fun k _ ↦ by
    calc ∫ ω, X k ω ∂μ
          = (∫ ω, ((if B k ω = true then (1 : ℝ) else 0) - p) ∂μ) * a k :=
            integral_mul_const (a k) _
      _ = ((∫ ω, (if B k ω = true then (1 : ℝ) else 0) ∂μ) - ∫ _ : Ω, p ∂μ) * a k := by
            rw [integral_sub (integrable_bool_indicator (hB_meas k)) (integrable_const p)]
      _ = (p - p) * a k := by
            rw [integral_bool_indicator (hB_meas k), hB_prob k, integral_const,
              probReal_univ, one_smul]
      _ = 0 := by ring
  have hX_bound : ∀ k ∈ (Finset.univ : Finset (Fin N)), ∀ᵐ ω ∂μ, |X k ω| ≤ 1 := fun k _ ↦ by
    filter_upwards with ω
    dsimp only [X]; rw [abs_mul]
    have h1 : |(if B k ω = true then (1 : ℝ) else 0) - p| ≤ 1 := by
      split_ifs
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [zero_sub, abs_neg, abs_of_nonneg hp_pos.le]; linarith
    exact (mul_le_mul h1 (ha k) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hX_sq (k : Fin N) : ∫ ω, X k ω ^ 2 ∂μ = a k ^ 2 * (p * (1 - p)) := by
    have hpt (ω : Ω) :
        X k ω ^ 2 = ((1 - 2 * p) * (if B k ω = true then (1 : ℝ) else 0) + p ^ 2) * a k ^ 2 := by
      dsimp only [X]; split_ifs <;> ring
    calc ∫ ω, X k ω ^ 2 ∂μ
          = ∫ ω, ((1 - 2 * p) * (if B k ω = true then (1 : ℝ) else 0) + p ^ 2) * a k ^ 2 ∂μ :=
            integral_congr_ae (Filter.Eventually.of_forall hpt)
      _ = (∫ ω, ((1 - 2 * p) * (if B k ω = true then (1 : ℝ) else 0) + p ^ 2) ∂μ) * a k ^ 2 :=
            integral_mul_const _ _
      _ = ((1 - 2 * p) * (∫ ω, (if B k ω = true then (1 : ℝ) else 0) ∂μ) +
            ∫ _ : Ω, p ^ 2 ∂μ) * a k ^ 2 := by
            rw [integral_add ((integrable_bool_indicator (hB_meas k)).const_mul _)
              (integrable_const _), integral_const_mul]
      _ = ((1 - 2 * p) * p + p ^ 2) * a k ^ 2 := by
            rw [integral_bool_indicator (hB_meas k), hB_prob k, integral_const,
              probReal_univ, one_smul]
      _ = a k ^ 2 * (p * (1 - p)) := by ring
  set v0 : ℝ := ∑ k : Fin N, ∫ ω, X k ω ^ 2 ∂μ
  set v : ℝ := (M : ℝ) * ((N : ℝ) - (M : ℝ)) / (N : ℝ)
  have hv_eq : v = (N : ℝ) * (p * (1 - p)) := by dsimp only [v, p]; field_simp [hN_pos.ne']
  have hv0_le : v0 ≤ v := by
    rw [hv_eq]
    calc v0 = ∑ k : Fin N, a k ^ 2 * (p * (1 - p)) := Finset.sum_congr rfl fun k _ ↦ hX_sq k
      _ ≤ ∑ _k : Fin N, 1 * (p * (1 - p)) := Finset.sum_le_sum fun k _ ↦ by
            refine mul_le_mul_of_nonneg_right ?_ (by nlinarith)
            have hsq1 : a k ^ 2 ≤ 1 ^ 2 := by
              rw [← sq_abs]; exact sq_le_sq₀ (abs_nonneg _) zero_le_one |>.mpr (ha k)
            linarith
      _ = (N : ℝ) * (p * (1 - p)) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hv0_nonneg : 0 ≤ v0 := Finset.sum_nonneg fun k _ ↦ by
    rw [hX_sq k]; exact mul_nonneg (sq_nonneg _) (by nlinarith)
  rcases hv0_nonneg.eq_or_lt with hv0_zero | hv0_pos
  · have ha_zero : ∀ k : Fin N, a k = 0 := by
      have hsum_zero : ∑ k : Fin N, a k ^ 2 * (p * (1 - p)) = 0 :=
        (Finset.sum_congr rfl fun k _ ↦ (hX_sq k).symm).trans hv0_zero.symm
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ ↦ mul_nonneg (sq_nonneg _) (by nlinarith))).mp hsum_zero
      intro k
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (hterm k (Finset.mem_univ k))).resolve_right
        (by nlinarith))
    have hempty : {ω | t ≤ |∑ k : Fin N, X k ω|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [Finset.sum_eq_zero fun k _ ↦ by simp [X, ha_zero k], abs_zero]
      exact ht
    change μ.real {ω | t ≤ |∑ k : Fin N, X k ω|} ≤ _
    rw [hempty, measureReal_empty]; positivity
  · have hben := hX_indep.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate (s := Finset.univ)
      hX_meas hX_mean hX_bound zero_lt_one hv0_pos ht.le
    have hbern := exp_neg_bennettRate_le_exp_neg_bernstein (b := 1) (v := v0) (ε := t)
      zero_lt_one hv0_pos ht.le
    have hexp_mono :
        Real.exp (-t ^ 2 / (2 * (v0 + 1 * t / 3))) ≤ Real.exp (-t ^ 2 / (2 * (v + t / 3))) := by
      apply Real.exp_le_exp.mpr
      rw [one_mul, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)
    exact hben.trans (mul_le_mul_of_nonneg_left (hbern.trans hexp_mono) zero_le_two)

/-- Cardinality concentration for `bernoulliRowSubset`: under `16 log N ≤ M ≤ N / 3` (`N ≥ 2`),
`ℙ(| |𝓜| - M | > M / 2) ≤ 2 N⁻¹`. -/
theorem measureReal_card_bernoulliRowSubset_gt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N M : ℕ} (hN : 2 ≤ N)
    (hM_low : 16 * Real.log (N : ℝ) ≤ (M : ℝ)) (hM_high : (M : ℝ) ≤ (N : ℝ) / 3)
    (B : Fin N → Ω → Bool) (hB_meas : ∀ k : Fin N, Measurable (B k))
    (hB_indep : iIndepFun B μ)
    (hB_prob : ∀ k : Fin N, μ.real {ω | B k ω = true} = (M : ℝ) / (N : ℝ)) :
    μ.real {ω | (M : ℝ) / 2 < |((bernoulliRowSubset B ω).card : ℝ) - (M : ℝ)|} ≤
      2 * (N : ℝ)⁻¹ := by
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hM_pos : 0 < M := Nat.cast_pos.mp hM_real_pos
  have hMN : M < N := Nat.cast_lt (α := ℝ).mp (by linarith)
  have hdiff_eq (ω : Ω) :
      ((bernoulliRowSubset B ω).card : ℝ) - (M : ℝ) =
        ∑ k : Fin N, ((if B k ω = true then (1 : ℝ) else 0) - (M : ℝ) / (N : ℝ)) * 1 := by
    simp only [mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, card_bernoulliRowSubset_eq_sum]
    rw [mul_div_cancel₀ _ hN_pos.ne']
  have hsub :
      {ω | (M : ℝ) / 2 < |((bernoulliRowSubset B ω).card : ℝ) - (M : ℝ)|} ⊆
        {ω | (M : ℝ) / 2 ≤ |∑ k : Fin N,
          ((if B k ω = true then (1 : ℝ) else 0) - (M : ℝ) / (N : ℝ)) * 1|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [← hdiff_eq ω]; exact hω.le
  have hbern := measureReal_abs_sum_weighted_bernoulli_ge_le hM_pos hMN B hB_meas hB_indep hB_prob
    (fun _ ↦ (1 : ℝ)) (fun _ ↦ by simp) (t := (M : ℝ) / 2) (by positivity)
  set v : ℝ := (M : ℝ) * ((N : ℝ) - (M : ℝ)) / (N : ℝ)
  have hv_le : v ≤ (M : ℝ) := by dsimp only [v]; rw [div_le_iff₀ hN_pos]; nlinarith
  have hv_pos : 0 < v := div_pos (mul_pos hM_real_pos (by linarith)) hN_pos
  have hexp_le :
      Real.exp (-((M : ℝ) / 2) ^ 2 / (2 * (v + (M : ℝ) / 2 / 3))) ≤ (N : ℝ)⁻¹ := by
    have hinv : Real.exp (-Real.log (N : ℝ)) = (N : ℝ)⁻¹ := by
      rw [Real.exp_neg, Real.exp_log hN_pos]
    rw [← hinv]
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    nlinarith
  exact (measureReal_mono hsub).trans (hbern.trans (mul_le_mul_of_nonneg_left hexp_le zero_le_two))

private lemma bernstein_exponent_ge_three_log {N M : ℕ} (hN : 2 ≤ N)
    (hM_low : 16 * Real.log (N : ℝ) ≤ (M : ℝ)) (hM_high : (M : ℝ) ≤ (N : ℝ) / 3) :
    let v : ℝ := (M : ℝ) * ((N : ℝ) - (M : ℝ)) / (N : ℝ)
    let t : ℝ := (1 / 2 : ℝ) * Real.sqrt (59 * v * Real.log (N : ℝ))
    Real.exp (-t ^ 2 / (2 * (v + t / 3))) ≤ ((N : ℝ) ^ 3)⁻¹ := by
  intro v t
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hv_ge : (32 / 3 : ℝ) * Real.log (N : ℝ) ≤ v := by
    dsimp only [v]; rw [le_div_iff₀ hN_pos]; nlinarith
  have hv_pos : 0 < v := by linarith
  have ht_nonneg : 0 ≤ t := by positivity
  have ht_sq : t ^ 2 = (59 / 4 : ℝ) * v * Real.log (N : ℝ) := by
    dsimp only [t]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have ht_le_2v : t ≤ 2 * v := by
    have hsq : t ^ 2 ≤ (2 * v) ^ 2 := by rw [ht_sq]; nlinarith
    nlinarith
  have hexp_eq : Real.exp (-(((3 : ℕ) : ℝ) * Real.log (N : ℝ))) = ((N : ℝ) ^ 3)⁻¹ := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hN_pos]
  rw [← hexp_eq]
  apply Real.exp_le_exp.mpr
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity), ht_sq]
  norm_num; nlinarith

/-- Pairwise off-diagonal DFT sum concentration: for distinct `l ≠ l'`, the unnormalized complex
sum `Z(ω) = ∑_{k ∈ 𝓜(ω)} conj(U_{k, l}) U_{k, l'}` has real and imaginary parts each bounded by
`t = (1/2) √(59 M (N - M) log N / N)` outside a set of measure at most `4 N⁻³`. -/
theorem measureReal_offDiag_dftSum_gt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N M : ℕ} (hN : 2 ≤ N)
    (hM_low : 16 * Real.log (N : ℝ) ≤ (M : ℝ)) (hM_high : (M : ℝ) ≤ (N : ℝ) / 3)
    (B : Fin N → Ω → Bool) (hB_meas : ∀ k : Fin N, Measurable (B k))
    (hB_indep : iIndepFun B μ)
    (hB_prob : ∀ k : Fin N, μ.real {ω | B k ω = true} = (M : ℝ) / (N : ℝ))
    {l l' : Fin N} (hll' : l ≠ l') :
    let v : ℝ := (M : ℝ) * ((N : ℝ) - (M : ℝ)) / (N : ℝ)
    let t : ℝ := (1 / 2 : ℝ) * Real.sqrt (59 * v * Real.log (N : ℝ))
    let Z : Ω → ℂ := fun ω ↦ ∑ k ∈ bernoulliRowSubset B ω, star (dftEntry N k l) * dftEntry N k l'
    μ.real {ω | t < |(Z ω).re| ∨ t < |(Z ω).im|} ≤ 4 * ((N : ℝ) ^ 3)⁻¹ := by
  intro v t Z
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hM_pos : 0 < M := Nat.cast_pos.mp hM_real_pos
  have hMN : M < N := Nat.cast_lt (α := ℝ).mp (by linarith)
  have hv_pos : 0 < v := div_pos (mul_pos hM_real_pos (by linarith)) hN_pos
  have ht_pos : 0 < t := by positivity
  set p : ℝ := (M : ℝ) / (N : ℝ)
  set w : Fin N → ℂ := fun k ↦ star (dftEntry N k l) * dftEntry N k l'
  have hw_sum : ∑ k : Fin N, w k = 0 := by
    simpa [w, hll'] using sum_star_dftEntry_mul_dftEntry_rows N l l'
  have hw_norm (k : Fin N) : ‖w k‖ = 1 := by simp [w, norm_dftEntry]
  have hZ_eq (ω : Ω) :
      Z ω = ∑ k : Fin N, (((if B k ω = true then (1 : ℝ) else 0) - p : ℝ) : ℂ) * w k := by
    have h1 : Z ω = ∑ k : Fin N, (if B k ω = true then (1 : ℂ) else 0) * w k := by
      dsimp only [Z, w]; rw [bernoulliRowSubset_def, Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
    have h2 : ∑ k : Fin N, (p : ℂ) * w k = 0 := by rw [← Finset.mul_sum, hw_sum, mul_zero]
    have hsub : Z ω = (∑ k : Fin N, (if B k ω = true then (1 : ℂ) else 0) * w k) -
        ∑ k : Fin N, (p : ℂ) * w k := by rw [h1, h2, sub_zero]
    rw [hsub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> push_cast <;> ring
  have htail_comp (g : Ω → ℝ) (a : Fin N → ℝ) (ha : ∀ k, |a k| ≤ 1)
      (hg : ∀ ω, g ω = ∑ k : Fin N, ((if B k ω = true then (1 : ℝ) else 0) - p) * a k) :
      μ.real {ω | t < |g ω|} ≤ 2 * ((N : ℝ) ^ 3)⁻¹ := by
    have hsub : {ω | t < |g ω|} ⊆
        {ω | t ≤ |∑ k : Fin N, ((if B k ω = true then (1 : ℝ) else 0) - p) * a k|} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢; rw [← hg ω]; exact hω.le
    exact (measureReal_mono hsub).trans
      ((measureReal_abs_sum_weighted_bernoulli_ge_le hM_pos hMN B hB_meas hB_indep hB_prob a ha
        ht_pos).trans (mul_le_mul_of_nonneg_left
          (bernstein_exponent_ge_three_log hN hM_low hM_high) zero_le_two))
  have htail_re : μ.real {ω | t < |(Z ω).re|} ≤ 2 * ((N : ℝ) ^ 3)⁻¹ :=
    htail_comp (fun ω ↦ (Z ω).re) (fun k ↦ (w k).re)
      (fun k ↦ (Complex.abs_re_le_norm (w k)).trans_eq (hw_norm k)) fun ω ↦ by
        rw [hZ_eq ω, Complex.re_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have htail_im : μ.real {ω | t < |(Z ω).im|} ≤ 2 * ((N : ℝ) ^ 3)⁻¹ :=
    htail_comp (fun ω ↦ (Z ω).im) (fun k ↦ (w k).im)
      (fun k ↦ (Complex.abs_im_le_norm (w k)).trans_eq (hw_norm k)) fun ω ↦ by
        rw [hZ_eq ω, Complex.im_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hunion : {ω | t < |(Z ω).re| ∨ t < |(Z ω).im|} =
      {ω | t < |(Z ω).re|} ∪ {ω | t < |(Z ω).im|} := rfl
  rw [hunion]
  calc μ.real ({ω | t < |(Z ω).re|} ∪ {ω | t < |(Z ω).im|})
        ≤ μ.real {ω | t < |(Z ω).re|} + μ.real {ω | t < |(Z ω).im|} := measureReal_union_le _ _
    _ ≤ 2 * ((N : ℝ) ^ 3)⁻¹ + 2 * ((N : ℝ) ^ 3)⁻¹ := add_le_add htail_re htail_im
    _ = 4 * ((N : ℝ) ^ 3)⁻¹ := by ring

private lemma card_lt_pairs_fin (N : ℕ) :
    2 * ((Finset.univ.filter fun q : Fin N × Fin N ↦ q.1 < q.2).card : ℝ) =
      (N : ℝ) * ((N : ℝ) - 1) := by
  set S1 : Finset (Fin N × Fin N) := Finset.univ.filter fun q ↦ q.1 < q.2
  set S2 : Finset (Fin N × Fin N) := Finset.univ.filter fun q ↦ q.2 < q.1
  have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hunion : S1 ∪ S2 = (Finset.univ : Finset (Fin N)).offDiag := by
    ext ⟨a, b⟩
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag]
    exact ne_iff_lt_or_gt.symm
  have hcard_eq : S1.card = S2.card := by
    refine Finset.card_bij (fun q _ ↦ (q.2, q.1)) ?_ ?_ ?_
    · intro q hq; simpa [S1, S2] using hq
    · intro q1 _ q2 _ heq; exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro q hq; exact ⟨(q.2, q.1), by simpa [S1, S2] using hq, rfl⟩
  have hcard_nat : 2 * S1.card = N * N - N := by
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, ← hcard_eq] at h1
    omega
  have hcast : (2 * S1.card : ℝ) = ((N * N - N : ℕ) : ℝ) := by exact_mod_cast hcard_nat
  rw [Nat.cast_sub (Nat.le_mul_self N), Nat.cast_mul] at hcast
  linarith

/-- Sharper probability lower bound `1 - 4 N⁻¹` for **Theorem 3 (Geometry of random harmonic
frames, lines 578–590)**. -/
theorem geometry_of_random_harmonic_frames_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N M : ℕ} (hN : 2 ≤ N)
    (hM_low : 16 * Real.log (N : ℝ) ≤ (M : ℝ)) (hM_high : (M : ℝ) ≤ (N : ℝ) / 3)
    (B : Fin N → Ω → Bool) (hB_meas : ∀ k : Fin N, Measurable (B k))
    (hB_indep : iIndepFun B μ)
    (hB_prob : ∀ k : Fin N, μ.real {ω | B k ω = true} = (M : ℝ) / (N : ℝ)) :
    1 - 4 * (N : ℝ)⁻¹ ≤
      μ.real {ω : Ω |
        let 𝓜 := bernoulliRowSubset B ω
        let F := harmonicFrame 𝓜
        IsUnitNormFrame F ∧
        IsTightFrameWith F ((N : ℝ) / (𝓜.card : ℝ)) ∧
        spectralNorm F ^ 2 = (N : ℝ) / (𝓜.card : ℝ) ∧
        ((1 / 2 : ℝ) * (M : ℝ) ≤ (𝓜.card : ℝ) ∧ (𝓜.card : ℝ) ≤ (3 / 2 : ℝ) * (M : ℝ)) ∧
        averageCoherence F ≤ worstCaseCoherence F / Real.sqrt (𝓜.card : ℝ) ∧
        worstCaseCoherence F ≤
          Real.sqrt (118 * ((N : ℝ) - (M : ℝ)) * Real.log (N : ℝ) /
            ((M : ℝ) * (N : ℝ)))} := by
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := by linarith
  set v : ℝ := (M : ℝ) * ((N : ℝ) - (M : ℝ)) / (N : ℝ)
  set t : ℝ := (1 / 2 : ℝ) * Real.sqrt (59 * v * Real.log (N : ℝ))
  set pairs : Finset (Fin N × Fin N) := Finset.univ.filter fun q ↦ q.1 < q.2
  set Z : Fin N → Fin N → Ω → ℂ := fun l l' ω ↦
    ∑ k ∈ bernoulliRowSubset B ω, star (dftEntry N k l) * dftEntry N k l'
  set badCard : Set Ω :=
    {ω | (M : ℝ) / 2 < |((bernoulliRowSubset B ω).card : ℝ) - (M : ℝ)|}
  set badPair : Fin N × Fin N → Set Ω := fun q ↦
    {ω | t < |(Z q.1 q.2 ω).re| ∨ t < |(Z q.1 q.2 ω).im|}
  set badAll : Set Ω := badCard ∪ ⋃ q ∈ pairs, badPair q
  have hmeas_card_fn : Measurable (fun ω ↦ ((bernoulliRowSubset B ω).card : ℝ)) := by
    have hfun : (fun ω ↦ ((bernoulliRowSubset B ω).card : ℝ)) =
        fun ω ↦ ∑ k : Fin N, if B k ω = true then (1 : ℝ) else 0 :=
      funext fun ω ↦ card_bernoulliRowSubset_eq_sum B ω
    rw [hfun]
    exact Finset.measurable_sum _ fun k _ ↦
      (measurable_of_finite (fun b : Bool ↦ if b = true then (1 : ℝ) else 0)).comp (hB_meas k)
  have hmeas_badCard : MeasurableSet badCard :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (hmeas_card_fn.sub measurable_const))
  have hmeas_Z (l l' : Fin N) : Measurable (Z l l') := by
    have hfun : Z l l' = fun ω ↦
        ∑ k : Fin N, (if B k ω = true then (1 : ℂ) else 0) *
          (star (dftEntry N k l) * dftEntry N k l') := funext fun ω ↦ by
      dsimp only [Z]; rw [bernoulliRowSubset_def, Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
    rw [hfun]
    exact Finset.measurable_sum _ fun k _ ↦
      ((measurable_of_finite (fun b : Bool ↦ if b = true then (1 : ℂ) else 0)).comp
        (hB_meas k)).mul measurable_const
  have hmeas_badPair (q : Fin N × Fin N) : MeasurableSet (badPair q) :=
    (measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (Complex.measurable_re.comp (hmeas_Z q.1 q.2)))).union
      (measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (Complex.measurable_im.comp (hmeas_Z q.1 q.2))))
  have hmeas_badAll : MeasurableSet badAll :=
    hmeas_badCard.union (Finset.measurableSet_biUnion pairs fun q _ ↦ hmeas_badPair q)
  have hbadCard_le : μ.real badCard ≤ 2 * (N : ℝ)⁻¹ :=
    measureReal_card_bernoulliRowSubset_gt_le hN hM_low hM_high B hB_meas hB_indep hB_prob
  have hbadPairs_le : μ.real (⋃ q ∈ pairs, badPair q) ≤ 2 * (N : ℝ)⁻¹ := by
    have hcard := card_lt_pairs_fin N
    calc μ.real (⋃ q ∈ pairs, badPair q)
          ≤ ∑ q ∈ pairs, μ.real (badPair q) := measureReal_biUnion_finset_le pairs badPair
      _ ≤ ∑ _q ∈ pairs, 4 * ((N : ℝ) ^ 3)⁻¹ := Finset.sum_le_sum fun q hq ↦
            measureReal_offDiag_dftSum_gt_le hN hM_low hM_high B hB_meas hB_indep hB_prob
              (Finset.mem_filter.mp hq).2.ne
      _ = (pairs.card : ℝ) * (4 * ((N : ℝ) ^ 3)⁻¹) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 2 * ((N : ℝ) * ((N : ℝ) - 1)) * ((N : ℝ) ^ 3)⁻¹ := by
            have h2 : (pairs.card : ℝ) * (4 * ((N : ℝ) ^ 3)⁻¹) =
                2 * (2 * (pairs.card : ℝ)) * ((N : ℝ) ^ 3)⁻¹ := by ring
            rw [h2, hcard]
      _ ≤ 2 * (N : ℝ)⁻¹ := by
            rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
            have h1 : 2 * (N : ℝ)⁻¹ * (N : ℝ) ^ 3 = 2 * (N : ℝ) ^ 2 := by
              field_simp [hN_pos.ne']
            linarith
  have hbadAll_le : μ.real badAll ≤ 4 * (N : ℝ)⁻¹ := by
    calc μ.real badAll ≤ μ.real badCard + μ.real (⋃ q ∈ pairs, badPair q) :=
          measureReal_union_le _ _
      _ ≤ 2 * (N : ℝ)⁻¹ + 2 * (N : ℝ)⁻¹ := add_le_add hbadCard_le hbadPairs_le
      _ = 4 * (N : ℝ)⁻¹ := by ring
  have hsub : badAllᶜ ⊆
      {ω : Ω |
        let 𝓜 := bernoulliRowSubset B ω
        let F := harmonicFrame 𝓜
        IsUnitNormFrame F ∧
        IsTightFrameWith F ((N : ℝ) / (𝓜.card : ℝ)) ∧
        spectralNorm F ^ 2 = (N : ℝ) / (𝓜.card : ℝ) ∧
        ((1 / 2 : ℝ) * (M : ℝ) ≤ (𝓜.card : ℝ) ∧ (𝓜.card : ℝ) ≤ (3 / 2 : ℝ) * (M : ℝ)) ∧
        averageCoherence F ≤ worstCaseCoherence F / Real.sqrt (𝓜.card : ℝ) ∧
        worstCaseCoherence F ≤
          Real.sqrt (118 * ((N : ℝ) - (M : ℝ)) * Real.log (N : ℝ) /
            ((M : ℝ) * (N : ℝ)))} := by
    intro ω hω
    have hnotCard : ¬ (M : ℝ) / 2 < |((bernoulliRowSubset B ω).card : ℝ) - (M : ℝ)| := fun h ↦
      hω (Or.inl h)
    have hcard_bounds := abs_le.mp (not_lt.mp hnotCard)
    set 𝓜 := bernoulliRowSubset B ω
    set F := harmonicFrame 𝓜
    have hcard_lo : (1 / 2 : ℝ) * (M : ℝ) ≤ (𝓜.card : ℝ) := by linarith
    have hcard_hi : (𝓜.card : ℝ) ≤ (3 / 2 : ℝ) * (M : ℝ) := by linarith
    have h𝓜_pos_real : (0 : ℝ) < (𝓜.card : ℝ) := by linarith
    have h𝓜_ge1 : 1 ≤ 𝓜.card := by
      have : 0 < 𝓜.card := Nat.cast_pos.mp h𝓜_pos_real
      omega
    have h𝓜_ne : 𝓜.Nonempty := Finset.card_pos.mp (by omega)
    have h2M_le : 2 * 𝓜.card ≤ N := by
      have : (2 * 𝓜.card : ℝ) ≤ (N : ℝ) := by linarith
      exact_mod_cast this
    have hpair_bound : ∀ l l' : Fin N, l < l' →
        ‖⟪frameCol F l, frameCol F l'⟫_ℂ‖ ≤
          Real.sqrt (118 * ((N : ℝ) - (M : ℝ)) * Real.log (N : ℝ) / ((M : ℝ) * (N : ℝ))) := by
      intro l l' hlt
      have hmem : (l, l') ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hnotPair : ¬ (t < |(Z l l' ω).re| ∨ t < |(Z l l' ω).im|) := fun h ↦
        hω (Or.inr (Set.mem_biUnion hmem h))
      have hre : |(Z l l' ω).re| ≤ t := not_lt.mp fun h ↦ hnotPair (Or.inl h)
      have him : |(Z l l' ω).im| ≤ t := not_lt.mp fun h ↦ hnotPair (Or.inr h)
      have ht_nonneg : 0 ≤ t := by positivity
      have ht_sq : t ^ 2 = (59 / 4 : ℝ) * v * Real.log (N : ℝ) := by
        dsimp only [t]
        rw [mul_pow, Real.sq_sqrt (by
          have : 0 ≤ v := div_nonneg (mul_nonneg hM_real_pos.le (by linarith)) hN_pos.le
          positivity)]
        ring
      have hZ_norm_sq : ‖Z l l' ω‖ ^ 2 ≤ 2 * t ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre_sq : (Z l l' ω).re * (Z l l' ω).re ≤ t ^ 2 := by
          rw [← sq, ← sq_abs]; exact sq_le_sq₀ (abs_nonneg _) ht_nonneg |>.mpr hre
        have him_sq : (Z l l' ω).im * (Z l l' ω).im ≤ t ^ 2 := by
          rw [← sq, ← sq_abs]; exact sq_le_sq₀ (abs_nonneg _) ht_nonneg |>.mpr him
        linarith
      have hinner_eq : ⟪frameCol F l, frameCol F l'⟫_ℂ = (𝓜.card : ℂ)⁻¹ * Z l l' ω := by
        rw [inner_frameCol_harmonicFrame]
        exact congrArg _ (Finset.sum_coe_sort 𝓜 fun k ↦ star (dftEntry N k l) * dftEntry N k l')
      have hinner_sq :
          ‖⟪frameCol F l, frameCol F l'⟫_ℂ‖ ^ 2 ≤
            118 * ((N : ℝ) - (M : ℝ)) * Real.log (N : ℝ) / ((M : ℝ) * (N : ℝ)) := by
        rw [hinner_eq, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow,
          ← div_eq_inv_mul]
        have hcard_sq : ((M : ℝ) / 2) ^ 2 ≤ (𝓜.card : ℝ) ^ 2 :=
          sq_le_sq₀ (by positivity) h𝓜_pos_real.le |>.mpr (by linarith)
        calc ‖Z l l' ω‖ ^ 2 / (𝓜.card : ℝ) ^ 2
              ≤ (2 * t ^ 2) / ((M : ℝ) / 2) ^ 2 :=
                div_le_div₀ (by positivity) hZ_norm_sq (by positivity) hcard_sq
          _ = 118 * ((N : ℝ) - (M : ℝ)) * Real.log (N : ℝ) / ((M : ℝ) * (N : ℝ)) := by
                rw [ht_sq]; dsimp only [v]; field_simp [hM_real_pos.ne', hN_pos.ne']; ring
      exact Real.le_sqrt_of_sq_le hinner_sq
    have hmu : worstCaseCoherence F ≤
        Real.sqrt (118 * ((N : ℝ) - (M : ℝ)) * Real.log (N : ℝ) / ((M : ℝ) * (N : ℝ))) := by
      rw [worstCaseCoherence_le_iff (Real.sqrt_nonneg _)]
      intro l l' hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hpair_bound l l' hlt
      · rw [norm_inner_symm]; exact hpair_bound l' l hgt
    exact ⟨isUnitNormFrame_harmonicFrame h𝓜_ne, isTightFrameWith_harmonicFrame h𝓜_ne,
      spectralNorm_sq_harmonicFrame h𝓜_ne, ⟨hcard_lo, hcard_hi⟩,
      averageCoherence_harmonicFrame_le h𝓜_ge1 h2M_le, hmu⟩
  calc 1 - 4 * (N : ℝ)⁻¹ ≤ 1 - μ.real badAll := by linarith
    _ = μ.real badAllᶜ := by rw [probReal_compl_eq_one_sub hmeas_badAll]
    _ ≤ _ := measureReal_mono hsub

/-- **Theorem 3 (Geometry of random harmonic frames, lines 578–590)**:
Let `U` be the `N × N` non-normalized DFT matrix (`dftMatrix N`), let `{B_k}` be independent
Bernoulli(`M / N`) row indicators, let `𝓜 = {k : B_k = true}`, and let `F = harmonicFrame 𝓜` be
the column-normalized `|𝓜| × N` harmonic frame. Provided `16 log N ≤ M ≤ N / 3` (`N ≥ 2`), with
probability strictly exceeding `1 - 4 N⁻¹ - N⁻²`, `F` is a unit norm tight frame with
`‖F‖₂² = N / |𝓜|` simultaneously satisfying:
* `(i)` `(1/2) M ≤ |𝓜| ≤ (3/2) M`,
* `(ii)` `ν_F ≤ μ_F / √|𝓜|`,
* `(iii)` `μ_F ≤ √(118 (N - M) log N / (M N))`. -/
theorem geometry_of_random_harmonic_frames {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N M : ℕ} (hN : 2 ≤ N)
    (hM_low : 16 * Real.log (N : ℝ) ≤ (M : ℝ)) (hM_high : (M : ℝ) ≤ (N : ℝ) / 3)
    (B : Fin N → Ω → Bool) (hB_meas : ∀ k : Fin N, Measurable (B k))
    (hB_indep : iIndepFun B μ)
    (hB_prob : ∀ k : Fin N, μ.real {ω | B k ω = true} = (M : ℝ) / (N : ℝ)) :
    1 - 4 * (N : ℝ)⁻¹ - ((N : ℝ) ^ 2)⁻¹ <
      μ.real {ω : Ω |
        let 𝓜 := bernoulliRowSubset B ω
        let F := harmonicFrame 𝓜
        IsUnitNormFrame F ∧
        IsTightFrameWith F ((N : ℝ) / (𝓜.card : ℝ)) ∧
        spectralNorm F ^ 2 = (N : ℝ) / (𝓜.card : ℝ) ∧
        ((1 / 2 : ℝ) * (M : ℝ) ≤ (𝓜.card : ℝ) ∧ (𝓜.card : ℝ) ≤ (3 / 2 : ℝ) * (M : ℝ)) ∧
        averageCoherence F ≤ worstCaseCoherence F / Real.sqrt (𝓜.card : ℝ) ∧
        worstCaseCoherence F ≤
          Real.sqrt (118 * ((N : ℝ) - (M : ℝ)) * Real.log (N : ℝ) /
            ((M : ℝ) * (N : ℝ)))} := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_sq_pos : (0 : ℝ) < ((N : ℝ) ^ 2)⁻¹ := by positivity
  exact lt_of_lt_of_le (by linarith)
    (geometry_of_random_harmonic_frames_ge hN hM_low hM_high B hB_meas hB_indep hB_prob)

end Papers.arxiv_1105_4279
