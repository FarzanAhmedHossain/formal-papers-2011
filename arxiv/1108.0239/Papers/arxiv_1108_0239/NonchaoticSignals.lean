module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiongping Dai, Yu Huang, and Mingqing Xiao,
"Stability Criteria via Common Non-strict Lyapunov Matrix for Discrete-time Linear Switched
Systems", arXiv:1108.0239 (v1), https://arxiv.org/abs/1108.0239. Original paper copyright (c)
2011 the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (Sections 5-6, https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.SwitchedSpectralRadius.WeakLyapunov

import Mathlib.Combinatorics.Pigeonhole

/-!
# Switched Linear Systems Driven by Nonchaotic Switching Signals

Stability theory for discrete-time switched linear systems driven by nonchaotic switching signals,
together with combinatorial properties of nonchaotic and generic switching signals over finite
alphabets (`arXiv:1108.0239v1`, Sections 1.1--1.2 and Section 2):

1. **Nonchaotic and generic switching signals** (`IsNonchaoticSignal`, `IsGenericSignal`):
   discrete-time nonchaoticity via constant blocks in windows `[n l, n l + m]`, constancy and
   eventual-constancy instances, shift invariance, periodic-signal genericity via surjectivity, and
   infinitely many transitions `a → b` (`a ≠ b`) for generic binary switching signals `ℕ → Fin 2`.
2. **Arbitrarily long constant blocks in nonchaotic signals**
   (`IsNonchaoticSignal.exists_mode_arbitrarily_long_blocks`): every nonchaotic signal over a
   finite nonempty alphabet admits a mode occurring in arbitrarily long contiguous blocks at
   arbitrarily large times, hence contains a constant signal in its shift $\omega$-limit set
   (`IsNonchaoticSignal.exists_tendsto_shift_const`).
3. **Power contraction below unit spectral radius**
   (`exists_matrixOpNorm_pow_lt_one_of_perronRoot_lt_one`,
   `exists_lyapunovOpNorm_pow_lt_one_of_perronRoot_lt_one`,
   `exists_l2_opNorm_pow_lt_one_of_perronRoot_lt_one`): if `perronRoot A < 1`, some positive power
   `A ^ N` (`N ≥ 1`) strictly contracts any induced matrix operator norm.
4. **Asymptotic stability under nonchaotic switching**
   (`isSwitchedStableAt_of_isProductBounded_of_isNonchaoticSignal`,
   `isSwitchedStableAt_of_isCommonWeakLyapunov_of_isNonchaoticSignal`): every product-bounded (in
   particular, common weak quadratic Lyapunov) finite family of Schur-stable matrices is
   asymptotically stable along every nonchaotic switching signal, contrasted with instability along
   the alternating chaotic signal for `Matrix.finTwoNilpotentSwitchPair`.

## Main declarations

* `Papers.arxiv_1108_0239.IsNonchaoticSignal`,
  `Papers.arxiv_1108_0239.isNonchaoticSignal_const`,
  `Papers.arxiv_1108_0239.isNonchaoticSignal_of_eventually_const`,
  `Papers.arxiv_1108_0239.isNonchaoticSignal_shift_iff`.
* `Papers.arxiv_1108_0239.IsGenericSignal`,
  `Papers.arxiv_1108_0239.isGenericSignal_shift_iff`,
  `Papers.arxiv_1108_0239.isGenericSignal_periodicSignal_iff`,
  `Papers.arxiv_1108_0239.IsGenericSignal.infinite_transitions_fin_two`.
* `Papers.arxiv_1108_0239.IsNonchaoticSignal.exists_mode_arbitrarily_long_blocks`,
  `Papers.arxiv_1108_0239.IsNonchaoticSignal.exists_tendsto_shift_const`.
* `Papers.arxiv_1108_0239.exists_matrixOpNorm_pow_lt_one_of_perronRoot_lt_one`,
  `Papers.arxiv_1108_0239.exists_lyapunovOpNorm_pow_lt_one_of_perronRoot_lt_one`,
  `Papers.arxiv_1108_0239.exists_l2_opNorm_pow_lt_one_of_perronRoot_lt_one`.
* `Papers.arxiv_1108_0239.isSwitchedStableAt_of_arbitrarily_long_blocks`,
  `Papers.arxiv_1108_0239.isSwitchedStableAt_of_isProductBounded_of_isNonchaoticSignal`,
  `Papers.arxiv_1108_0239.isSwitchedStableAt_of_isCommonWeakLyapunov_of_isNonchaoticSignal`,
  `Papers.arxiv_1108_0239.isSwitchedStableAt_of_hasCommonWeakLyapunov_of_isNonchaoticSignal`.
* `Papers.arxiv_1108_0239.not_isNonchaoticSignal_periodicSignal_fin_two`,
  `Papers.arxiv_1108_0239.exists_fin_two_commonWeakLyapunov_not_isAbsolutelyStable`,
  `Papers.arxiv_1108_0239.not_isSwitchedStableAt_finTwoNilpotentSwitchPair_alternating`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1108.0239v1`):
* Section 1.2 and Section 2 (lines 256 and 363):
  `IsNonchaoticSignal`, `isNonchaoticSignal_def`, `isNonchaoticSignal_iff`,
  `isNonchaoticSignal_const`, `isNonchaoticSignal_of_eventually_const`,
  `isNonchaoticSignal_shift_iff`, `IsGenericSignal`, `isGenericSignal_def`, `isGenericSignal_iff`,
  `isGenericSignal_shift_iff`, `isGenericSignal_periodicSignal_iff`,
  `IsGenericSignal.infinite_transitions_fin_two`.
* Section 1.2, Theorem A: `isSwitchedStableAt_of_isCommonWeakLyapunov_of_isNonchaoticSignal`,
  `isSwitchedStableAt_of_hasCommonWeakLyapunov_of_isNonchaoticSignal`,
  `not_isNonchaoticSignal_periodicSignal_fin_two`,
  `exists_fin_two_commonWeakLyapunov_not_isAbsolutelyStable`,
  `not_isSwitchedStableAt_finTwoNilpotentSwitchPair_alternating`.
* Section 2, Lemma 2.1:
  `IsNonchaoticSignal.exists_mode_arbitrarily_long_blocks`,
  `IsNonchaoticSignal.exists_tendsto_shift_const`.
* Section 2, Lemma 2.2:
  `exists_matrixOpNorm_pow_lt_one_of_perronRoot_lt_one`,
  `exists_lyapunovOpNorm_pow_lt_one_of_perronRoot_lt_one`,
  `exists_l2_opNorm_pow_lt_one_of_perronRoot_lt_one`.
* Section 2, Theorem 2.3:
  `isSwitchedStableAt_of_arbitrarily_long_blocks`,
  `isSwitchedStableAt_of_isProductBounded_of_isNonchaoticSignal`.
-/

public section

namespace Papers.arxiv_1108_0239

open Filter Set Matrix SymbolicDynamics.FullShift
open scoped Matrix Topology

/-! ### 1. Nonchaotic and generic switching signals -/

/-- A switching signal `σ : ℕ → κ` is *nonchaotic* (Balde–Jouan) if for every strictly increasing
sequence `n : ℕ → ℕ` and every `m ≥ 1`, there exists `δ : ℕ` with `2 ≤ δ ≤ m + 1` such that for
every `l₀ : ℕ`, some window `[n l, n l + m]` (`l ≥ l₀`) contains a discrete subinterval
`{a, ..., a + δ - 1}` of length `δ` (`n l ≤ a` and `a + δ ≤ n l + m + 1`) on which `σ` takes a
constant value `c : κ`. -/
def IsNonchaoticSignal {κ : Type*} (σ : ℕ → κ) : Prop :=
  ∀ ⦃n : ℕ → ℕ⦄, StrictMono n → ∀ ⦃m : ℕ⦄, 1 ≤ m →
    ∃ δ : ℕ, 2 ≤ δ ∧ δ ≤ m + 1 ∧
      ∀ l₀ : ℕ, ∃ l ≥ l₀, ∃ (a : ℕ) (c : κ),
        n l ≤ a ∧ a + δ ≤ n l + m + 1 ∧ ∀ i < δ, σ (a + i) = c

/-- Definitional unfolding of `IsNonchaoticSignal`. -/
theorem isNonchaoticSignal_def {κ : Type*} (σ : ℕ → κ) :
    IsNonchaoticSignal σ =
      ∀ ⦃n : ℕ → ℕ⦄, StrictMono n → ∀ ⦃m : ℕ⦄, 1 ≤ m →
        ∃ δ : ℕ, 2 ≤ δ ∧ δ ≤ m + 1 ∧
          ∀ l₀ : ℕ, ∃ l ≥ l₀, ∃ (a : ℕ) (c : κ),
            n l ≤ a ∧ a + δ ≤ n l + m + 1 ∧ ∀ i < δ, σ (a + i) = c := by rfl

@[simp, grind =]
theorem isNonchaoticSignal_iff {κ : Type*} {σ : ℕ → κ} :
    IsNonchaoticSignal σ ↔
      ∀ ⦃n : ℕ → ℕ⦄, StrictMono n → ∀ ⦃m : ℕ⦄, 1 ≤ m →
        ∃ δ : ℕ, 2 ≤ δ ∧ δ ≤ m + 1 ∧
          ∀ l₀ : ℕ, ∃ l ≥ l₀, ∃ (a : ℕ) (c : κ),
            n l ≤ a ∧ a + δ ≤ n l + m + 1 ∧ ∀ i < δ, σ (a + i) = c := by rfl

/-- Every eventually constant switching signal `σ : ℕ → κ` is nonchaotic. -/
theorem isNonchaoticSignal_of_eventually_const {κ : Type*} {σ : ℕ → κ} {k : κ}
    (h : ∀ᶠ t in atTop, σ t = k) : IsNonchaoticSignal σ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  intro n hn m hm
  refine ⟨m + 1, by omega, le_rfl, fun l₀ ↦ ?_⟩
  refine ⟨max l₀ N, le_max_left l₀ N, n (max l₀ N), k, le_rfl, le_rfl, fun i _ ↦ ?_⟩
  have hge : N ≤ n (max l₀ N) + i :=
    (le_max_right l₀ N).trans ((hn.id_le _).trans (Nat.le_add_right _ i))
  exact hN _ hge

/-- Every constant switching signal `fun _ ↦ k` is nonchaotic. -/
theorem isNonchaoticSignal_const {κ : Type*} (k : κ) :
    IsNonchaoticSignal (fun _ : ℕ ↦ k) :=
  isNonchaoticSignal_of_eventually_const (Eventually.of_forall fun _ ↦ rfl)

/-- Nonchaoticity of a switching signal is invariant under the left shift `shift s`. -/
theorem isNonchaoticSignal_shift_iff {κ : Type*} {s : ℕ} {σ : ℕ → κ} :
    IsNonchaoticSignal (shift s σ) ↔ IsNonchaoticSignal σ := by
  rw [isNonchaoticSignal_iff, isNonchaoticSignal_iff]
  constructor
  · intro h n hn m hm
    have hns : ∀ r : ℕ, s ≤ n (s + r) := fun r ↦
      (Nat.le_add_right s r).trans (hn.id_le (s + r))
    have hmono : StrictMono fun r : ℕ ↦ n (s + r) - s := fun r₁ r₂ hr ↦
      Nat.sub_lt_sub_right (hns r₁) (hn (Nat.add_lt_add_left hr s))
    obtain ⟨δ, hδ2, hδm, hsub⟩ := h hmono hm
    refine ⟨δ, hδ2, hδm, fun l₀ ↦ ?_⟩
    obtain ⟨r, hr, a', c, ha'_lo, ha'_hi, hconst⟩ := hsub l₀
    have hsr := hns r
    refine ⟨s + r, by omega, s + a', c, by omega, by omega, fun i hi ↦ ?_⟩
    have hval := hconst i hi
    rwa [shift_apply, ← add_assoc] at hval
  · intro h n hn m hm
    have hmono : StrictMono fun l : ℕ ↦ s + n l :=
      fun l₁ l₂ hl ↦ Nat.add_lt_add_left (hn hl) s
    obtain ⟨δ, hδ2, hδm, hsub⟩ := h hmono hm
    refine ⟨δ, hδ2, hδm, fun l₀ ↦ ?_⟩
    obtain ⟨l, hl, a, c, ha_lo, ha_hi, hconst⟩ := hsub l₀
    refine ⟨l, hl, a - s, c, by omega, by omega, fun i hi ↦ ?_⟩
    rw [shift_apply]
    have heq : s + (a - s + i) = a + i := by omega
    rw [heq]
    exact hconst i hi

/-- A switching signal `σ : ℕ → κ` is *generic* (Gurvits; *regular* in Balde–Jouan) if every
symbol `k : κ` occurs at infinitely many time indices `n : ℕ`. -/
def IsGenericSignal {κ : Type*} (σ : ℕ → κ) : Prop :=
  ∀ k : κ, {n : ℕ | σ n = k}.Infinite

/-- Definitional unfolding of `IsGenericSignal`. -/
theorem isGenericSignal_def {κ : Type*} (σ : ℕ → κ) :
    IsGenericSignal σ = ∀ k : κ, {n : ℕ | σ n = k}.Infinite := by rfl

@[simp, grind =]
theorem isGenericSignal_iff {κ : Type*} {σ : ℕ → κ} :
    IsGenericSignal σ ↔ ∀ k : κ, {n : ℕ | σ n = k}.Infinite := by rfl

/-- Genericity of a switching signal is invariant under the left shift `shift m`. -/
theorem isGenericSignal_shift_iff {κ : Type*} {m : ℕ} {σ : ℕ → κ} :
    IsGenericSignal (shift m σ) ↔ IsGenericSignal σ := by
  rw [isGenericSignal_iff, isGenericSignal_iff]
  constructor
  · intro h k
    refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
    obtain ⟨n, hn_eq, hn_gt⟩ := (h k).exists_gt N
    exact ⟨m + n, hn_eq, by omega⟩
  · intro h k
    refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
    obtain ⟨t, ht_eq, ht_gt⟩ := (h k).exists_gt (m + N)
    refine ⟨t - m, ?_, by omega⟩
    change σ (m + (t - m)) = k
    rwa [Nat.add_sub_of_le (by omega)]

/-- A periodic switching signal `periodicSignal hm w` (`m > 0`) is generic if and only if the
period word `w : Fin m → κ` is surjective. -/
theorem isGenericSignal_periodicSignal_iff {κ : Type*} {m : ℕ} (hm : 0 < m) (w : Fin m → κ) :
    IsGenericSignal (periodicSignal hm w) ↔ Function.Surjective w := by
  rw [isGenericSignal_iff]
  constructor
  · intro h k
    obtain ⟨n, hn⟩ := (h k).nonempty
    rw [Set.mem_ofPred_eq, periodicSignal_apply] at hn
    exact ⟨⟨n % m, Nat.mod_lt n hm⟩, hn⟩
  · intro hsurj k
    obtain ⟨i, rfl⟩ := hsurj k
    refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
    refine ⟨(N + 1) * m + i.val, ?_, ?_⟩
    · change periodicSignal hm w ((N + 1) * m + i.val) = w i
      rw [periodicSignal_apply]
      congr 1
      ext
      simp [Nat.mod_eq_of_lt i.isLt]
    · have hm1 : N + 1 ≤ (N + 1) * m := Nat.le_mul_of_pos_right (N + 1) hm
      omega

/-- For any generic binary switching signal `σ : ℕ → Fin 2` and any distinct modes `a ≠ b` in
`Fin 2`, the transition `σ n = a ∧ σ (n + 1) = b` occurs infinitely many times. -/
theorem IsGenericSignal.infinite_transitions_fin_two {σ : ℕ → Fin 2} {a b : Fin 2}
    (hσ : IsGenericSignal σ) (hab : a ≠ b) :
    {n : ℕ | σ n = a ∧ σ (n + 1) = b}.Infinite := by
  classical
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  obtain ⟨n₁, hn₁_eq, hn₁_gt⟩ := (isGenericSignal_iff.mp hσ a).exists_gt N
  obtain ⟨n₂, hn₂_eq, hn₂_gt⟩ := (isGenericSignal_iff.mp hσ b).exists_gt n₁
  have hex : ∃ d : ℕ, σ (n₁ + 1 + d) = b :=
    ⟨n₂ - (n₁ + 1), by rwa [Nat.add_sub_of_le (by omega)]⟩
  let d₀ : ℕ := Nat.find hex
  have hd₀_spec : σ (n₁ + 1 + d₀) = b := Nat.find_spec hex
  refine ⟨n₁ + d₀, ⟨?_, ?_⟩, by omega⟩
  · cases hcases : d₀ with
    | zero => simpa using hn₁_eq
    | succ d' =>
      have hmin : σ (n₁ + 1 + d') ≠ b := Nat.find_min hex (by omega : d' < d₀)
      rw [show n₁ + (d' + 1) = n₁ + 1 + d' by omega]
      generalize σ (n₁ + 1 + d') = x at hmin ⊢
      fin_cases a <;> fin_cases b <;> fin_cases x <;> tauto
  · rwa [show n₁ + d₀ + 1 = n₁ + 1 + d₀ by omega]

/-! ### 2. Arbitrarily long constant blocks in nonchaotic signals -/

private lemma exists_strictMono_of_forall_exists_ge {P : ℕ → Prop}
    (hP : ∀ l₀ : ℕ, ∃ l ≥ l₀, P l) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i : ℕ, P (φ i) := by
  choose nxt hnxt_ge hnxt_P using hP
  let φ : ℕ → ℕ := fun i ↦ Nat.rec (nxt 0) (fun _ acc ↦ nxt (acc + 1)) i
  have hmono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun i ↦ Nat.lt_of_succ_le (hnxt_ge (φ i + 1))
  refine ⟨φ, hmono, fun i ↦ ?_⟩
  cases i with
  | zero => exact hnxt_P 0
  | succ j => exact hnxt_P (φ j + 1)

/-- Every nonchaotic switching signal `σ : ℕ → κ` over a finite alphabet `κ` admits at least one
mode `k : κ` occurring in contiguous blocks of arbitrary length `l ≥ 1` at arbitrarily large
starting indices `n ≥ l'`. -/
theorem IsNonchaoticSignal.exists_mode_arbitrarily_long_blocks {κ : Type*} [Finite κ]
    {σ : ℕ → κ} (hσ : IsNonchaoticSignal σ) :
    ∃ k : κ, ∀ l ≥ 1, ∀ l' : ℕ, ∃ n ≥ l', ∀ j < l, σ (n + j) = k := by
  obtain ⟨k, hk_inf⟩ := Finite.exists_infinite_fiber σ
  have hk_set : {t : ℕ | σ t = k}.Infinite := Set.infinite_coe_iff.mp hk_inf
  have hk_freq : ∀ l₀ : ℕ, ∃ t ≥ l₀, σ t = k := fun l₀ ↦ by
    obtain ⟨t, ht_eq, ht_gt⟩ := hk_set.exists_gt l₀
    exact ⟨t, ht_gt.le, ht_eq⟩
  have hblocks : ∀ r : ℕ, ∃ n : ℕ → ℕ, StrictMono n ∧
      ∀ (i : ℕ), ∀ j < r + 1, σ (n i + j) = k := by
    intro r
    induction r with
    | zero =>
      obtain ⟨n, hn_mono, hn_eq⟩ := exists_strictMono_of_forall_exists_ge hk_freq
      refine ⟨n, hn_mono, fun i j hj ↦ ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0
      simpa using hn_eq i
    | succ r ih =>
      obtain ⟨n, hn_mono, hn_blk⟩ := ih
      have hn'_mono : StrictMono fun i : ℕ ↦ n i + r :=
        fun i₁ i₂ hi ↦ Nat.add_lt_add_right (hn_mono hi) r
      obtain ⟨δ, hδ2, hδm, hsub⟩ := isNonchaoticSignal_iff.mp hσ hn'_mono (le_rfl : 1 ≤ 1)
      have hδ_eq : δ = 2 := by omega
      subst hδ_eq
      have hstep : ∀ l₀ : ℕ, ∃ l ≥ l₀, ∀ j < r + 2, σ (n l + j) = k := fun l₀ ↦ by
        obtain ⟨l, hl, a, c, ha_lo, ha_hi, hconst⟩ := hsub l₀
        have ha_eq : a = n l + r := by omega
        subst ha_eq
        have hc0 : σ (n l + r) = c := by simpa using hconst 0 (by omega)
        have hkr : σ (n l + r) = k := hn_blk l r (Nat.lt_succ_self r)
        have hc_eq : c = k := hc0.symm.trans hkr
        have hc1 : σ (n l + (r + 1)) = k := by
          have h1 := hconst 1 (by omega)
          rwa [← add_assoc, ← hc_eq]
        refine ⟨l, hl, fun j hj ↦ ?_⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj_lt | rfl
        · exact hn_blk l j hj_lt
        · exact hc1
      obtain ⟨φ, hφ_mono, hφ_blk⟩ := exists_strictMono_of_forall_exists_ge hstep
      exact ⟨n ∘ φ, hn_mono.comp hφ_mono, hφ_blk⟩
  refine ⟨k, fun l hl l' ↦ ?_⟩
  obtain ⟨n, hn_mono, hn_blk⟩ := hblocks (l - 1)
  refine ⟨n l', hn_mono.id_le l', fun j hj ↦ ?_⟩
  exact hn_blk l' j (by omega)

/-- For every nonchaotic switching signal `σ : ℕ → κ` over a finite topological alphabet `κ`, some
strictly increasing shift subsequence `(shift 1)^[m r] σ` converges in the product topology to a
constant switching signal `fun _ ↦ k`. -/
theorem IsNonchaoticSignal.exists_tendsto_shift_const {κ : Type*} [Finite κ]
    [TopologicalSpace κ] {σ : ℕ → κ} (hσ : IsNonchaoticSignal σ) :
    ∃ (k : κ) (m : ℕ → ℕ), StrictMono m ∧
      Tendsto (fun r ↦ (shift (1 : ℕ))^[m r] σ) atTop (𝓝 (fun _ : ℕ ↦ k)) := by
  obtain ⟨k, hk⟩ := hσ.exists_mode_arbitrarily_long_blocks
  choose nxt hnxt_ge hnxt_blk using fun r prev : ℕ ↦ hk (r + 1) (Nat.succ_pos r) prev
  let m : ℕ → ℕ := fun r ↦ Nat.rec (nxt 0 0) (fun s acc ↦ nxt (s + 1) (acc + 1)) r
  have hm_mono : StrictMono m :=
    strictMono_nat_of_lt_succ fun s ↦ Nat.lt_of_succ_le (hnxt_ge (s + 1) (m s + 1))
  have hm_blk : ∀ r : ℕ, ∀ j < r + 1, σ (m r + j) = k := fun r ↦ by
    cases r with
    | zero => exact hnxt_blk 0 0
    | succ s => exact hnxt_blk (s + 1) (m s + 1)
  refine ⟨k, m, hm_mono, tendsto_pi_nhds.mpr fun j ↦ tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop j] with r hr
  rw [shift_one_iterate, shift_apply]
  exact (hm_blk r j (Nat.lt_succ_of_le hr)).symm

/-! ### 3. Contraction of matrix powers below unit spectral radius -/

section PowerContraction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma tendsto_pow_atTop_zero_of_perronRoot_lt_one {A : Matrix ι ι ℝ}
    (hρ : perronRoot A < 1) :
    Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0) := by
  obtain ⟨C, _, ρ, ⟨hρ0, hρ1⟩, hbound⟩ := exists_norm_pow_le_of_perronRoot_lt hρ
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hrhs : Tendsto (fun k : ℕ ↦ C * ρ ^ k) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul C
  refine squeeze_zero_norm (fun k ↦ ?_) hrhs
  simpa only [Real.norm_eq_abs] using hbound k i j

/-- For any real matrix `A : Matrix ι ι ℝ` with `perronRoot A < 1` and any vector norm
`v : Seminorm ℝ (ι → ℝ)` (`∀ x, v x = 0 → x = 0`), there exists an integer `N ≥ 1` such that the
induced matrix operator norm satisfies `v.matrixOpNorm (A ^ N) < 1`. -/
theorem exists_matrixOpNorm_pow_lt_one_of_perronRoot_lt_one {A : Matrix ι ι ℝ}
    {v : Seminorm ℝ (ι → ℝ)} (hv0 : ∀ x, v x = 0 → x = 0) (hρ : perronRoot A < 1) :
    ∃ N ≥ 1, v.matrixOpNorm (A ^ N) < 1 := by
  have htend : Tendsto (fun k : ℕ ↦ v.matrixOpNorm (A ^ k)) atTop (𝓝 0) :=
    (v.tendsto_zero_iff_matrixOpNorm_tendsto_zero hv0).mp
      (tendsto_pow_atTop_zero_of_perronRoot_lt_one hρ)
  have hev := (eventually_ge_atTop 1).and (htend.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨N, hN1, hN_lt⟩ := hev.exists
  exact ⟨N, hN1, hN_lt⟩

/-- For any positive-definite matrix `P : Matrix ι ι ℝ` and any real matrix `A : Matrix ι ι ℝ`
with `perronRoot A < 1`, there exists `N ≥ 1` such that `lyapunovOpNorm P (A ^ N) < 1`. -/
theorem exists_lyapunovOpNorm_pow_lt_one_of_perronRoot_lt_one {P A : Matrix ι ι ℝ}
    (hP : P.PosDef) (hρ : perronRoot A < 1) :
    ∃ N ≥ 1, lyapunovOpNorm P (A ^ N) < 1 := by
  obtain ⟨N, hN1, hN_lt⟩ := exists_matrixOpNorm_pow_lt_one_of_perronRoot_lt_one
    hP.eq_zero_of_toLyapunovSeminorm_eq_zero hρ
  rw [hP.posSemidef.matrixOpNorm_eq_lyapunovOpNorm] at hN_lt
  exact ⟨N, hN1, hN_lt⟩

/-- For any real matrix `A : Matrix ι ι ℝ` with `perronRoot A < 1`, there exists `N ≥ 1` such that
the Euclidean `L²` operator norm satisfies `‖A ^ N‖ < 1`. -/
theorem exists_l2_opNorm_pow_lt_one_of_perronRoot_lt_one {A : Matrix ι ι ℝ}
    (hρ : perronRoot A < 1) :
    open scoped Matrix.Norms.L2Operator in
    ∃ N ≥ 1, ‖A ^ N‖ < 1 := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨N, hN1, hN_lt⟩ := exists_lyapunovOpNorm_pow_lt_one_of_perronRoot_lt_one PosDef.one hρ
  rw [lyapunovOpNorm_one] at hN_lt
  exact ⟨N, hN1, hN_lt⟩

end PowerContraction

/-! ### 4. Stability of product-bounded and weak-Lyapunov systems under nonchaotic switching -/

section NonchaoticStability

variable {κ ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma matrixOpNorm_pow_le {v : Seminorm ℝ (ι → ℝ)} (hv0 : ∀ x, v x = 0 → x = 0)
    (M : Matrix ι ι ℝ) : ∀ l : ℕ, v.matrixOpNorm (M ^ l) ≤ v.matrixOpNorm M ^ l
  | 0 => by
    rw [pow_zero, pow_zero, v.matrixOpNorm_le_iff hv0 zero_le_one]
    intro x; simp
  | l + 1 => by
    rw [pow_succ', pow_succ']
    exact (v.matrixOpNorm_mul_le hv0 M (M ^ l)).trans
      (mul_le_mul_of_nonneg_left (matrixOpNorm_pow_le hv0 M l) (v.matrixOpNorm_nonneg hv0 M))

private lemma matrixOpNorm_switchedProd_le_one {S : κ → Matrix ι ι ℝ}
    {v : Seminorm ℝ (ι → ℝ)} (hv0 : ∀ x, v x = 0 → x = 0)
    (hmode : ∀ m : κ, v.matrixOpNorm (S m) ≤ 1) (τ : ℕ → κ) :
    ∀ t : ℕ, v.matrixOpNorm (switchedProd S τ t) ≤ 1
  | 0 => by
    rw [switchedProd_zero, v.matrixOpNorm_le_iff hv0 zero_le_one]
    intro x; simp
  | t + 1 => by
    rw [switchedProd_succ]
    exact (v.matrixOpNorm_mul_le hv0 _ _).trans
      ((mul_le_mul (hmode (τ t)) (matrixOpNorm_switchedProd_le_one hv0 hmode τ t)
        (v.matrixOpNorm_nonneg hv0 _) zero_le_one).trans_eq (one_mul 1))

private lemma switchedProd_shift_eq_pow_of_const (S : κ → Matrix ι ι ℝ) {σ : ℕ → κ}
    {k : κ} {n : ℕ} :
    ∀ {L : ℕ}, (∀ j < L, σ (n + j) = k) →
      switchedProd S (shift n σ) L = (S k) ^ L
  | 0, _ => by simp
  | L + 1, h => by
    rw [switchedProd_succ, shift_apply, h L (Nat.lt_succ_self L),
      switchedProd_shift_eq_pow_of_const S (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)), pow_succ']

/-- If `S : κ → Matrix ι ι ℝ` is uniformly product-bounded and a switching signal `σ : ℕ → κ`
contains arbitrarily long contiguous blocks of a single Schur-stable mode `k`
(`perronRoot (S k) < 1`), then `S` is asymptotically stable along `σ`. -/
theorem isSwitchedStableAt_of_arbitrarily_long_blocks {S : κ → Matrix ι ι ℝ}
    {σ : ℕ → κ} {k : κ} (hS : IsProductBounded S) (hρ : perronRoot (S k) < 1)
    (hblk : ∀ l ≥ 1, ∃ n : ℕ, ∀ j < l, σ (n + j) = k) :
    IsSwitchedStableAt S σ := by
  let _ : Nonempty κ := ⟨k⟩
  let v : Seminorm ℝ (ι → ℝ) := hS.extremalSeminorm
  have hv0 : ∀ x : ι → ℝ, v x = 0 → x = 0 := fun _ ↦ hS.extremalSeminorm_eq_zero_iff.mp
  have hmode : ∀ m : κ, v.matrixOpNorm (S m) ≤ 1 := fun m ↦ by
    rw [v.matrixOpNorm_le_iff hv0 zero_le_one]
    intro x; rw [one_mul]; exact hS.extremalSeminorm_mulVec_le m x
  obtain ⟨N, hN1, hN_lt⟩ := exists_matrixOpNorm_pow_lt_one_of_perronRoot_lt_one hv0 hρ
  let q : ℝ := v.matrixOpNorm ((S k) ^ N)
  have hq_nn : 0 ≤ q := v.matrixOpNorm_nonneg hv0 _
  have hq_tend : Tendsto (fun l : ℕ ↦ q ^ l) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hN_lt
  rw [isSwitchedStableAt_iff, v.tendsto_zero_iff_matrixOpNorm_tendsto_zero hv0,
    Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨l, hl1, hl_lt⟩ :=
    ((eventually_ge_atTop 1).and (hq_tend.eventually (gt_mem_nhds hε))).exists
  have hNl1 : 1 ≤ N * l := Nat.mul_pos hN1 hl1
  obtain ⟨n₀, hn₀_blk⟩ := hblk (N * l) hNl1
  refine ⟨n₀ + N * l, fun t ht ↦ ?_⟩
  have hsplit : t = (t - (n₀ + N * l)) + (N * l + n₀) := by omega
  have hprod : switchedProd S σ t =
      switchedProd S (shift (N * l + n₀) σ) (t - (n₀ + N * l)) *
        ((S k) ^ (N * l) * switchedProd S σ n₀) := by
    conv_lhs => rw [hsplit]
    rw [switchedProd_add, switchedProd_add, switchedProd_shift_eq_pow_of_const S hn₀_blk]
  have hle : v.matrixOpNorm (switchedProd S σ t) ≤ q ^ l := by
    rw [hprod]
    have h1 := matrixOpNorm_switchedProd_le_one hv0 hmode
      (shift (N * l + n₀) σ) (t - (n₀ + N * l))
    have h2 := matrixOpNorm_switchedProd_le_one hv0 hmode σ n₀
    have hmid : v.matrixOpNorm ((S k) ^ (N * l)) ≤ q ^ l := by
      rw [pow_mul]
      exact matrixOpNorm_pow_le hv0 ((S k) ^ N) l
    calc v.matrixOpNorm _
        ≤ v.matrixOpNorm (switchedProd S (shift (N * l + n₀) σ) (t - (n₀ + N * l))) *
          v.matrixOpNorm ((S k) ^ (N * l) * switchedProd S σ n₀) := v.matrixOpNorm_mul_le hv0 _ _
      _ ≤ 1 * (v.matrixOpNorm ((S k) ^ (N * l)) * v.matrixOpNorm (switchedProd S σ n₀)) :=
          mul_le_mul h1 (v.matrixOpNorm_mul_le hv0 _ _) (v.matrixOpNorm_nonneg hv0 _) zero_le_one
      _ ≤ 1 * (q ^ l * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hmid h2 (v.matrixOpNorm_nonneg hv0 _) (pow_nonneg hq_nn l)) zero_le_one
      _ = q ^ l := by ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (v.matrixOpNorm_nonneg hv0 _)]
  exact hle.trans_lt hl_lt

/-- Every uniformly product-bounded finite family `S : κ → Matrix ι ι ℝ` satisfying
`perronRoot (S k) < 1` for all `k : κ` is asymptotically stable along every nonchaotic switching
signal `σ : ℕ → κ`. -/
theorem isSwitchedStableAt_of_isProductBounded_of_isNonchaoticSignal [Finite κ]
    {S : κ → Matrix ι ι ℝ} {σ : ℕ → κ} (hS : IsProductBounded S)
    (hρ : ∀ k : κ, perronRoot (S k) < 1) (hσ : IsNonchaoticSignal σ) :
    IsSwitchedStableAt S σ := by
  rcases isEmpty_or_nonempty κ with _ | _
  · exact (IsEmpty.false (σ 0)).elim
  · obtain ⟨k, hk⟩ := hσ.exists_mode_arbitrarily_long_blocks
    exact isSwitchedStableAt_of_arbitrarily_long_blocks hS (hρ k) fun l hl ↦
      let ⟨n, _, hn⟩ := hk l hl 0
      ⟨n, hn⟩

/-- If `S : κ → Matrix ι ι ℝ` over a finite switching alphabet `κ` admits a common weak quadratic
Lyapunov matrix `P` and satisfies `perronRoot (S k) < 1` for all `k : κ`, then `S` is
asymptotically stable along every nonchaotic switching signal `σ : ℕ → κ`. -/
theorem isSwitchedStableAt_of_isCommonWeakLyapunov_of_isNonchaoticSignal [Finite κ]
    {S : κ → Matrix ι ι ℝ} {P : Matrix ι ι ℝ} {σ : ℕ → κ} (hL : IsCommonWeakLyapunov S P)
    (hρ : ∀ k : κ, perronRoot (S k) < 1) (hσ : IsNonchaoticSignal σ) :
    IsSwitchedStableAt S σ :=
  isSwitchedStableAt_of_isProductBounded_of_isNonchaoticSignal hL.isProductBounded hρ hσ

/-- Existential weak-Lyapunov form of nonchaotic switched stability: if `HasCommonWeakLyapunov S`
and `perronRoot (S k) < 1` for all `k : κ`, then `S` is switched-stable along every nonchaotic
signal `σ : ℕ → κ`. -/
theorem isSwitchedStableAt_of_hasCommonWeakLyapunov_of_isNonchaoticSignal [Finite κ]
    {S : κ → Matrix ι ι ℝ} {σ : ℕ → κ} (hL : HasCommonWeakLyapunov S)
    (hρ : ∀ k : κ, perronRoot (S k) < 1) (hσ : IsNonchaoticSignal σ) :
    IsSwitchedStableAt S σ := by
  obtain ⟨P, hP⟩ := hasCommonWeakLyapunov_iff.mp hL
  exact isSwitchedStableAt_of_isCommonWeakLyapunov_of_isNonchaoticSignal hP hρ hσ

end NonchaoticStability

/-! ### 5. Non-vacuity and chaotic-instability separation on `Fin 2` -/

/-- For any two distinct modes `u ≠ v` in `κ`, the period-`2` alternating signal
`periodicSignal Nat.zero_lt_two ![u, v]` is not nonchaotic. -/
theorem not_isNonchaoticSignal_periodicSignal_fin_two {κ : Type*} {u v : κ} (huv : u ≠ v) :
    ¬ IsNonchaoticSignal (periodicSignal Nat.zero_lt_two ![u, v]) := by
  intro hnc
  obtain ⟨δ, hδ2, hδm, hsub⟩ := isNonchaoticSignal_iff.mp hnc strictMono_id (le_rfl : 1 ≤ 1)
  have hδ_eq : δ = 2 := by omega
  subst hδ_eq
  obtain ⟨_, -, a, c, _, _, hconst⟩ := hsub 0
  have h0 : periodicSignal Nat.zero_lt_two ![u, v] a = c := by simpa using hconst 0 (by omega)
  have heq : periodicSignal Nat.zero_lt_two ![u, v] a =
      periodicSignal Nat.zero_lt_two ![u, v] (a + 1) := h0.trans (hconst 1 (by omega)).symm
  simp only [periodicSignal_apply] at heq
  rcases Nat.mod_two_eq_zero_or_one a with hmod | hmod
  · have hmod1 : (a + 1) % 2 = 1 := by omega
    simp only [hmod, hmod1] at heq; exact huv heq
  · have hmod1 : (a + 1) % 2 = 0 := by omega
    simp only [hmod, hmod1] at heq; exact huv heq.symm

/-- Non-vacuity and sharpness of nonchaotic weak-Lyapunov stability on `ℝ²`: there exists a
non-commuting pair `S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ` with common weak Lyapunov matrix `1` and
`perronRoot (S k) < 1` for both modes (hence switched-stable along every nonchaotic signal
`σ : ℕ → Fin 2`) that is not absolutely stable. -/
theorem exists_fin_two_commonWeakLyapunov_not_isAbsolutelyStable :
    ∃ S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      IsCommonWeakLyapunov S 1 ∧ (∀ k : Fin 2, perronRoot (S k) < 1) ∧
        (∀ σ : ℕ → Fin 2, IsNonchaoticSignal σ → IsSwitchedStableAt S σ) ∧
        ¬ IsAbsolutelyStable S := by
  let S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![Matrix.of ![![(0 : ℝ), 1], ![0, 0]], Matrix.of ![![(0 : ℝ), 0], ![1, 0]]]
  have hL : IsCommonWeakLyapunov S 1 := isCommonWeakLyapunov_iff.mpr
    ⟨PosDef.one, fun k ↦ match k with
      | 0 => vaidyanathanLiu_sharpness_fin_two.2.1
      | 1 => by
        have hsub : 1 - (S 1)ᵀ * 1 * S 1 = diagonal ![(0 : ℝ), 1] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hsub]; exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num⟩
  have hρ : ∀ k : Fin 2, perronRoot (S k) < 1 := fun k ↦ match k with
    | 0 => by
      rw [show S 0 = Matrix.of ![![(0 : ℝ), 1], ![0, 0]] from rfl, perronRoot_fin_two_nilpotent]
      exact zero_lt_one
    | 1 => by
      have hsq : (S 1) ^ 2 = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [S, sq, Matrix.mul_apply, Fin.sum_univ_two]
      have hnn : ∀ i j, 0 ≤ S 1 i j := fun i j ↦ by
        fin_cases i <;> fin_cases j <;> norm_num [S]
      have hrow : ∀ i : Fin 2, ∑ j : Fin 2, ((S 1) ^ 2) i j < (1 : ℝ) ^ 2 := fun i ↦ by
        rw [hsq]; simp
      have hlt := perronRoot_lt_of_pow_rowSum_lt hnn Nat.zero_lt_two hrow
      exact (pow_lt_pow_iff_left₀ (perronRoot_nonneg _) zero_le_one (by omega)).mp hlt
  have hnot_abs : ¬ IsAbsolutelyStable S := fun habs ↦ by
    let σ := periodicSignal Nat.zero_lt_two ![(1 : Fin 2), 0]
    have hfix : ∀ q : ℕ, switchedProd S σ (2 * q) *ᵥ ![(1 : ℝ), 0] = ![(1 : ℝ), 0] := fun q ↦ by
      induction q with
      | zero => simp
      | succ q ih =>
        have hσ0 : σ (2 * q) = 1 := by simp [σ]
        have hσ1 : σ (2 * q + 1) = 0 := by simp [σ, Nat.add_mod]
        rw [show 2 * (q + 1) = 2 * q + 1 + 1 by omega, switchedProd_succ, switchedProd_succ,
          ← mulVec_mulVec, ← mulVec_mulVec, ih, hσ0, hσ1]
        ext i; fin_cases i <;> simp [S, mulVec, dotProduct, Fin.sum_univ_two]
    have hsub : StrictMono fun q : ℕ ↦ 2 * q :=
      fun _ _ h ↦ Nat.mul_lt_mul_of_pos_left h Nat.zero_lt_two
    have ht0 := (tendsto_pi_nhds.mp (isSwitchedStableAt_iff_forall_mulVec.mp
      (isAbsolutelyStable_iff.mp habs σ) ![(1 : ℝ), 0]) 0).comp hsub.tendsto_atTop
    have ht1 : Tendsto (fun q : ℕ ↦ (switchedProd S σ (2 * q) *ᵥ ![(1 : ℝ), 0]) 0) atTop (𝓝 1) :=
      tendsto_const_nhds.congr fun q ↦ by rw [hfix q]; rfl
    exact zero_ne_one (tendsto_nhds_unique ht0 ht1)
  exact ⟨S, hL, hρ, fun _ hσ ↦ isSwitchedStableAt_of_isCommonWeakLyapunov_of_isNonchaoticSignal
    hL hρ hσ, hnot_abs⟩

/-- Sharpness of the nonchaoticity hypothesis on `finTwoNilpotentSwitchPair`: the pair is
product-bounded with `∀ k, perronRoot (finTwoNilpotentSwitchPair k) < 1` (hence switched-stable
along every nonchaotic signal `σ : ℕ → Fin 2`), yet is unstable along the generic alternating
signal `periodicSignal Nat.zero_lt_two ![1, 0]`. -/
theorem not_isSwitchedStableAt_finTwoNilpotentSwitchPair_alternating :
    IsProductBounded finTwoNilpotentSwitchPair ∧
      (∀ k : Fin 2, perronRoot (finTwoNilpotentSwitchPair k) < 1) ∧
      IsGenericSignal (periodicSignal Nat.zero_lt_two ![(1 : Fin 2), 0]) ∧
      ¬ IsSwitchedStableAt finTwoNilpotentSwitchPair
          (periodicSignal Nat.zero_lt_two ![(1 : Fin 2), 0]) := by
  refine ⟨isProductBounded_finTwoNilpotentSwitchPair, fun k ↦ ?_, ?_, ?_⟩
  · match k with
    | 0 => rw [perronRoot_finTwoNilpotentSwitchPair_modes.1]; exact zero_lt_one
    | 1 => rw [perronRoot_finTwoNilpotentSwitchPair_modes.2]; exact zero_lt_one
  · rw [isGenericSignal_periodicSignal_iff]
    intro y; match y with | 0 => exact ⟨1, rfl⟩ | 1 => exact ⟨0, rfl⟩
  · rw [isSwitchedStableAt_periodicSignal_iff, perronRoot_finWordProd_finTwoNilpotentSwitchPair]
    exact lt_irrefl 1

end Papers.arxiv_1108_0239
