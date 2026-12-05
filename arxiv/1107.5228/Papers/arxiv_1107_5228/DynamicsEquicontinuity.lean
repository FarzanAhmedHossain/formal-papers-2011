module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Dennunzio, Enrico Formenti, Julien
   Provillard, "Non-Uniform Cellular Automata: classes, dynamics, and decidability",
   arXiv:1107.5228 (v1), https://arxiv.org/abs/1107.5228. Original paper copyright (c) 2011 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1107_5228.StronglyBlocking

/-!
# Equicontinuity and Almost Equicontinuity of Non-Uniform Cellular Automata

This module formalizes Kůrka's characterization of equicontinuity for cellular automata via
strongly blocking words and ultimate periodicity of `dν-CA`, together with almost equicontinuity
and equicontinuity inheritance for `n`-compatible `rν-CA` under standard Lean axioms.

## Main declarations

* **Almost equicontinuity and equicontinuity of `n`-compatible `rν-CA`**:
  `almostEquicontinuous_of_isStronglyBlockingWord_of_isNCompatible`,
  `equicontinuous_of_forall_isStronglyBlockingWord_of_isNCompatible`,
  `equicontinuous_of_ca_isEquicontinuous_of_isNCompatible`.
* **Equicontinuity, strongly blocking words, and `dν-CA` ultimate periodicity**:
  `kurka_stronglyBlocking_dnuCA_tfae`, `ca_equicontinuous_iff_forall_dnuCA_isUltimatelyPeriodic`,
  `kurka_stronglyBlocking_radius_zero_counterexample`.

## Source correspondence

Corresponds to Section 6 (lines 1018–1174) of `latajou.tex`
(`arXiv:1107.5228v1`):

* Characterization of CA equicontinuity via strongly `r`-blocking words and `dν-CA` ultimate
  periodicity: `kurka_stronglyBlocking_dnuCA_tfae`,
  `ca_equicontinuous_iff_forall_dnuCA_isUltimatelyPeriodic`.
* Almost equicontinuity and equicontinuity of `n`-compatible `rν-CA`:
  `almostEquicontinuous_of_isStronglyBlockingWord_of_isNCompatible`,
  `equicontinuous_of_forall_isStronglyBlockingWord_of_isNCompatible`,
  `equicontinuous_of_ca_isEquicontinuous_of_isNCompatible`.

## Formalization Notes

* In Theorem `\ref{prop:kequi}` (`latajou.tex`, lines 1018–1025), equivalence with condition (2)
  (existence of `k > 0` such that every word of length `k` is strongly `r`-blocking) requires
  `0 < r`, since the definition of strongly `s`-blocking words (`latajou.tex`, line 1004) requires
  `0 < s ≤ l` whereas radius-`0` rules are permitted in Section 3
  (`kurka_stronglyBlocking_radius_zero_counterexample`). Equivalence `(1) ↔ (3)` holds for all
  `r ≥ 0` (`ca_equicontinuous_iff_forall_dnuCA_isUltimatelyPeriodic`).
-/

@[expose] public section

namespace Papers.arxiv_1107_5228

section EquicontinuityTheorems

private lemma iterate_mul_add_eq_of_iterate_add_eq {α : Type*} {G : α → α} {p q : ℕ} {z : α}
    (hpq : G^[p + q] z = G^[q] z) (m : ℕ) :
    G^[m * p + q] z = G^[q] z := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (m + 1) * p + q = m * p + (p + q) := by ring
    rw [h1, Function.iterate_add_apply, hpq, ← Function.iterate_add_apply, ih]

/-- An `l`-compatible `rν-CA` admitting a strongly `f.radius`-blocking word of length `l` is
almost equicontinuous. -/
theorem almostEquicontinuous_of_isStronglyBlockingWord_of_isNCompatible
    {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {f : LocalRule A} {l : ℕ} {u : Fin l → A}
    (hu : IsStronglyBlockingWord f f.radius u) {H : NonUniformCA A}
    (hH : IsNCompatible H l f) :
    let _ := cantorMetricSpace A
    IsAlmostEquicontinuous H.globalRule := by
  obtain ⟨hHrad, hHcomp⟩ := isNCompatible_iff.mp hH
  obtain ⟨hf, _, d, hdl, hshift⟩ := isStronglyBlockingWord_agrees_on_shift hu
  refine isAlmostEquicontinuous_of_agrees_on_cylinders H f.radius hf hHrad l u d hdl fun k ↦ ?_
  obtain ⟨k₁, k₂, hk₁, hk₂, hloc₁, hloc₂⟩ := hHcomp (k + l)
  refine ⟨k₁, k₂, by omega, by omega, ?_, ?_⟩
  · exact hshift H k₁ fun j ↦ hloc₁ _ (by omega) (by omega)
  · exact hshift H k₂ fun j ↦ hloc₂ _ (by omega) (by omega)

/-- A `k`-compatible `rν-CA` for which every word of length `k` is strongly `f.radius`-blocking
is equicontinuous. -/
theorem equicontinuous_of_forall_isStronglyBlockingWord_of_isNCompatible
    {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {f : LocalRule A} {k : ℕ}
    (hk : ∀ u : Fin k → A, IsStronglyBlockingWord f f.radius u)
    {H : NonUniformCA A} (hH : IsNCompatible H k f) :
    let _ := cantorMetricSpace A
    IsEquicontinuous H.globalRule := by
  let _ := cantorMetricSpace A
  dsimp only
  rw [isEquicontinuous_iff]
  rcases isEmpty_or_nonempty A with _ | ⟨⟨a₀⟩⟩
  · exact fun _ _ ↦ ⟨1, one_pos, fun x ↦ isEmptyElim (x 0)⟩
  have hf : 0 < f.radius := (hk (fun _ ↦ a₀)).1
  obtain ⟨hHrad, hHcomp⟩ := isNCompatible_iff.mp hH
  intro ε hε
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε one_half_lt_one
  obtain ⟨k₁, k₂, hk₁, hk₂, hloc₁, hloc₂⟩ := hHcomp (m + k)
  let M : ℕ := (max (-k₂) (k₁ + (k : ℤ))).natAbs
  refine ⟨(1 / 2 : ℝ) ^ M, by positivity, fun x y hxy t ↦ ?_⟩
  rw [cantorMetricSpace_dist] at hxy ⊢
  have hxy' : ∀ i : ℤ, |i| ≤ (M : ℤ) → x i = y i := cantorDist_lt_pow_half_iff.mp hxy
  have hxy_int : ∀ i : ℤ, k₂ ≤ i → i < k₁ + (k : ℤ) → x i = y i :=
    fun i hi1 hi2 ↦ hxy' i (by rw [abs_le]; omega)
  let u₁ : Fin k → A := fun j ↦ x (k₁ + (j.1 : ℤ))
  let u₂ : Fin k → A := fun j ↦ x (k₂ + (j.1 : ℤ))
  have hxu₁ : x ∈ cylinder u₁ k₁ := (mem_cylinder_iff).mpr fun _ ↦ rfl
  have hxu₂ : x ∈ cylinder u₂ k₂ := (mem_cylinder_iff).mpr fun _ ↦ rfl
  have hyu₁ : y ∈ cylinder u₁ k₁ :=
    (mem_cylinder_iff).mpr fun j ↦ (hxy_int _ (by omega) (by omega)).symm
  have hyu₂ : y ∈ cylinder u₂ k₂ :=
    (mem_cylinder_iff).mpr fun j ↦ (hxy_int _ (by omega) (by omega)).symm
  obtain ⟨_, _, d₁, hd₁, hs₁⟩ := isStronglyBlockingWord_agrees_on_shift (hk u₁)
  obtain ⟨_, _, d₂, hd₂, hs₂⟩ := isStronglyBlockingWord_agrees_on_shift (hk u₂)
  have hwalls : ∀ t' : ℕ, ∀ i : ℤ, k₂ + (d₂ : ℤ) ≤ i → i < k₁ + (d₁ : ℤ) + (f.radius : ℤ) →
      H.globalRule^[t'] x i = H.globalRule^[t'] y i := by
    refine two_walls_agrees hHrad (fun i hi1 hi2 ↦ hxy_int i (by omega) (by omega))
      (fun t' i hi1 hi2 ↦ ?_) (fun t' i hi1 hi2 ↦ ?_)
    · have hij : i = k₂ + (d₂ : ℤ) +
          ((⟨(i - (k₂ + (d₂ : ℤ))).natAbs, by omega⟩ : Fin f.radius).1 : ℤ) := by
        dsimp only; omega
      rw [hij]
      exact hs₂ H k₂ (fun j ↦ hloc₂ _ (by omega) (by omega)) x y hxu₂ hyu₂ t'
        ⟨(i - (k₂ + (d₂ : ℤ))).natAbs, by omega⟩
    · have hij : i = k₁ + (d₁ : ℤ) +
          ((⟨(i - (k₁ + (d₁ : ℤ))).natAbs, by omega⟩ : Fin f.radius).1 : ℤ) := by
        dsimp only; omega
      rw [hij]
      exact hs₁ H k₁ (fun j ↦ hloc₁ _ (by omega) (by omega)) x y hxu₁ hyu₁ t'
        ⟨(i - (k₁ + (d₁ : ℤ))).natAbs, by omega⟩
  refine (cantorDist_lt_pow_half_iff.mpr fun i hi ↦ ?_).trans hm
  rw [abs_le] at hi
  exact hwalls t i (by omega) (by omega)

private def reduceSeqIdx (p q n : ℕ) : ℕ :=
  if n < q then n else (n - q) % p + q

private lemma reduceSeqIdx_le {p q n : ℕ} (hp : 0 < p) : reduceSeqIdx p q n ≤ p + q := by
  by_cases hnq : n < q
  · simp only [reduceSeqIdx, ite_eq_left hnq]; omega
  · simp only [reduceSeqIdx, ite_eq_right hnq]
    have := Nat.mod_lt (n - q) hp
    omega

private lemma seq_reduceSeqIdx {α : Type*} (seq : ℕ → α) {p q : ℕ}
    (hpq : ∀ i : ℕ, seq (i + (p + q)) = seq (i + q)) (n : ℕ) :
    seq n = seq (reduceSeqIdx p q n) := by
  by_cases hnq : n < q
  · simp only [reduceSeqIdx, ite_eq_left hnq]
  · simp only [reduceSeqIdx, ite_eq_right hnq]
    have hadd : ∀ m r : ℕ, seq (m * p + (r + q)) = seq (r + q) := by
      intro m r
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 : (m + 1) * p + (r + q) = (m * p + r) + (p + q) := by ring
        have h2 : m * p + (r + q) = (m * p + r) + q := by ring
        rw [h1, hpq (m * p + r), ← h2, ih]
    have hn : n = (n - q) / p * p + ((n - q) % p + q) := by
      have hdm := Nat.div_add_mod (n - q) p
      rw [Nat.mul_comm] at hdm
      omega
    conv_lhs => rw [hn]
    exact hadd ((n - q) / p) ((n - q) % p)

private lemma iterate_mul_fix {α : Type*} {G : α → α} {p : ℕ} {z : α}
    (hpz : G^[p] z = z) (c : ℕ) : G^[c * p] z = z := by
  induction c with
  | zero => simp
  | succ c ih =>
    have h1 : (c + 1) * p = c * p + p := by ring
    rw [h1, Function.iterate_add_apply, hpz, ih]

private lemma ultimatelyPeriodic_of_agree_outside_finset
    {A : Type*} [Finite A] (H : NonUniformCA A) (F : (ℤ → A) → (ℤ → A))
    {p q : ℕ} (hp : 0 < p) (hpq : ∀ x : ℤ → A, F^[p + q] x = F^[q] x)
    (I : Finset ℤ)
    (hout : ∀ x : ℤ → A, ∀ t : ℕ, ∀ i : ℤ, i ∉ I → H.globalRule^[t] x i = F^[t] x i) :
    IsUltimatelyPeriodic H.globalRule := by
  let _ := Fintype.ofFinite A
  let B := I → A
  let N : ℕ := Fintype.card B
  let Q : ℕ := q + N * p
  let P : ℕ := Nat.factorial (N + 1) * p
  rw [isUltimatelyPeriodic_iff]
  refine ⟨P, Q, Nat.mul_pos (Nat.factorial_pos _) hp, fun x ↦ ?_⟩
  let φ : Fin (N + 1) → B := fun m i ↦ H.globalRule^[q + m.1 * p] x i.1
  have hcard : Fintype.card B < Fintype.card (Fin (N + 1)) := by simp [N]
  obtain ⟨m₁, m₂, hm_ne, hm_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard
  have hpair : ∀ a b : Fin (N + 1), a.1 < b.1 → φ a = φ b →
      H.globalRule^[P + Q] x = H.globalRule^[Q] x := by
    intro a b hab hφ
    have hstep_eq : H.globalRule^[q + b.1 * p] x = H.globalRule^[q + a.1 * p] x := by
      funext i
      by_cases hi : i ∈ I
      · exact (congrFun hφ ⟨i, hi⟩).symm
      · rw [hout x (q + b.1 * p) i hi, hout x (q + a.1 * p) i hi]
        have h1 : q + b.1 * p = b.1 * p + q := by ring
        have h2 : q + a.1 * p = a.1 * p + q := by ring
        rw [h1, h2, iterate_mul_add_eq_of_iterate_add_eq (hpq x),
          iterate_mul_add_eq_of_iterate_add_eq (hpq x)]
    let z : ℤ → A := H.globalRule^[q + a.1 * p] x
    have hz_per : H.globalRule^[(b.1 - a.1) * p] z = z := by
      have hdecomp : q + b.1 * p = (b.1 - a.1) * p + (q + a.1 * p) := by
        have hmul : (b.1 - a.1) * p + a.1 * p = b.1 * p := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      dsimp [z]
      rw [← Function.iterate_add_apply, ← hdecomp, hstep_eq]
    have hdvd : (b.1 - a.1) ∣ Nat.factorial (N + 1) :=
      Nat.dvd_factorial (by omega) (by omega)
    obtain ⟨c, hc⟩ := hdvd
    have hP_eq : P = c * ((b.1 - a.1) * p) := by
      dsimp [P]
      rw [hc]
      ring
    have hQ_eq : Q = (N - a.1) * p + (q + a.1 * p) := by
      have ha_le : a.1 ≤ N := by omega
      have hmul : (N - a.1) * p + a.1 * p = N * p := by
        rw [← Nat.add_mul, Nat.sub_add_cancel ha_le]
      dsimp [Q]
      omega
    rw [hP_eq, hQ_eq]
    have hPQ : c * ((b.1 - a.1) * p) + ((N - a.1) * p + (q + a.1 * p)) =
        (N - a.1) * p + (c * ((b.1 - a.1) * p) + (q + a.1 * p)) := by ring
    have h1 : H.globalRule^[c * ((b.1 - a.1) * p) + ((N - a.1) * p + (q + a.1 * p))] x =
        H.globalRule^[(N - a.1) * p] (H.globalRule^[c * ((b.1 - a.1) * p)] z) := by
      rw [hPQ, Function.iterate_add_apply, Function.iterate_add_apply]
    rw [h1, iterate_mul_fix hz_per c, ← Function.iterate_add_apply]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hm_ne) with hlt | hlt
  · exact hpair m₁ m₂ hlt hm_eq
  · exact hpair m₂ m₁ hlt hm_eq.symm

private lemma dnuCA_isUltimatelyPeriodic_of_forall_stronglyBlockingWord
    {A : Type*} [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    (f : LocalRule A) (hf : 0 < f.radius) (k : ℕ)
    (hblock : ∀ u : Fin k → A, IsStronglyBlockingWord f f.radius u)
    (H : NonUniformCA A) (K : ℕ) (hDNU : IsDNUCAWith H K f) :
    IsUltimatelyPeriodic H.globalRule := by
  let _ := cantorMetricSpace A
  let H_unif : NonUniformCA A := ⟨fun _ ↦ f⟩
  have hcompat : IsNCompatible H_unif k f :=
    ⟨fun _ ↦ rfl, fun m ↦ ⟨((m + 1 : ℕ) : ℤ), -((m + 1 : ℕ) : ℤ),
      by omega, by omega, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩⟩
  have heq_ca : IsEquicontinuous (caGlobalRule f) :=
    equicontinuous_of_forall_isStronglyBlockingWord_of_isNCompatible hblock hcompat
  have hca_iff := ca_equicontinuous_iff_isUltimatelyPeriodic f
  dsimp only at hca_iff
  obtain ⟨p, q, hp, hpq⟩ := isUltimatelyPeriodic_iff.mp (hca_iff.mp heq_ca)
  let R : ℕ := max f.radius
    ((Finset.Icc (-(K : ℤ)) (K : ℤ)).sup fun i ↦ (H.localRule i).radius)
  have hR_ge : f.radius ≤ R := le_max_left _ _
  let M : ℕ := (R + 2) * k
  let sR : ℤ := (K : ℤ) + 1
  let sL : ℤ := -((K : ℤ) + 1 + (M : ℤ))
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    subst hk0'
    exact Nat.not_lt_zero 0 (hf.trans_le (hblock Fin.elim0).2.1)
  have hH_right : ∀ j : ℤ, sR ≤ j → H.localRule j = f := fun j hj ↦
    isDNUCAWith_iff.mp hDNU j (by rw [abs_of_nonneg (by omega)]; omega)
  have hH_left : ∀ j : ℤ, j < sL + (M : ℤ) → H.localRule j = f := fun j hj ↦
    isDNUCAWith_iff.mp hDNU j (by rw [abs_of_neg (by omega)]; omega)
  have h_right : ∀ x : ℤ → A, ∀ t : ℕ, ∀ i : ℤ, sR + (k : ℤ) ≤ i →
      H.globalRule^[t] x i = (caGlobalRule f)^[t] x i := by
    intro x t i hi
    let m : ℕ := (i - sR).natAbs / k
    let u₁ : Fin k → A := fun j ↦ x (sR + (j.1 : ℤ))
    let u₂ : Fin k → A := fun j ↦ x (sR + (((m + 1) * k : ℕ) : ℤ) + (j.1 : ℤ))
    obtain ⟨d₁, hd₁, hs₁⟩ := isStronglyBlockingWord_agrees_across_rules hf (hblock u₁)
    obtain ⟨d₂, hd₂, hs₂⟩ := isStronglyBlockingWord_agrees_across_rules hf (hblock u₂)
    have hwalls := two_walls_agrees_across (H₁ := H) (H₂ := H_unif) (r := f.radius)
      (x₁ := x) (x₂ := x)
      (a := sR + (d₁ : ℤ)) (b := sR + (((m + 1) * k : ℕ) : ℤ) + (d₂ : ℤ))
      (fun j hj1 hj2 ↦ ⟨hH_right j (by omega), by rw [hH_right j (by omega)]⟩)
      (fun _ _ _ ↦ rfl)
      (fun t' j hj1 hj2 ↦ by
        have hij : j = sR + (d₁ : ℤ) +
            ((⟨(j - (sR + (d₁ : ℤ))).natAbs, by omega⟩ : Fin f.radius).1 : ℤ) := by
          dsimp only; omega
        rw [hij]
        exact hs₁ H H_unif sR sR (fun s : Fin k ↦ hH_right (sR + (s.1 : ℤ)) (by omega))
          (fun _ ↦ rfl) x x ((mem_cylinder_iff).mpr fun _ ↦ rfl)
          ((mem_cylinder_iff).mpr fun _ ↦ rfl)
          t' ⟨(j - (sR + (d₁ : ℤ))).natAbs, by omega⟩)
      (fun t' j hj1 hj2 ↦ by
        have hij : j = sR + (((m + 1) * k : ℕ) : ℤ) + (d₂ : ℤ) +
            ((⟨(j - (sR + (((m + 1) * k : ℕ) : ℤ) + (d₂ : ℤ))).natAbs,
              by omega⟩ : Fin f.radius).1 : ℤ) := by
          dsimp only; omega
        rw [hij]
        exact hs₂ H H_unif (sR + (((m + 1) * k : ℕ) : ℤ)) (sR + (((m + 1) * k : ℕ) : ℤ))
          (fun s : Fin k ↦ hH_right (sR + (((m + 1) * k : ℕ) : ℤ) + (s.1 : ℤ)) (by omega))
          (fun _ ↦ rfl) x x ((mem_cylinder_iff).mpr fun _ ↦ rfl)
          ((mem_cylinder_iff).mpr fun _ ↦ rfl)
          t' ⟨(j - (sR + (((m + 1) * k : ℕ) : ℤ) + (d₂ : ℤ))).natAbs, by omega⟩)
    have him : i < sR + (((m + 1) * k : ℕ) : ℤ) := by
      have hlt : (i - sR).natAbs < ((i - sR).natAbs / k + 1) * k := by
        have hdm := Nat.div_add_mod (i - sR).natAbs k
        have hmod := Nat.mod_lt (i - sR).natAbs hk_pos
        rw [Nat.mul_comm] at hdm
        nlinarith
      have habs : ((i - sR).natAbs : ℤ) = i - sR := Int.natAbs_of_nonneg (by omega)
      have hcast : ((i - sR).natAbs : ℤ) < (((m + 1) * k : ℕ) : ℤ) := by
        dsimp [m]
        exact Int.ofNat_lt.mpr hlt
      omega
    exact hwalls t i (by omega) (by omega)
  have h_left : ∀ x : ℤ → A, ∀ t : ℕ, ∀ i : ℤ, i < sL + (R : ℤ) →
      H.globalRule^[t] x i = (caGlobalRule f)^[t] x i := by
    intro x t i hi
    let m : ℕ := (sL + (R : ℤ) - i).natAbs / k
    let k₁ : ℤ := sL - (((m + 2) * k : ℕ) : ℤ)
    let k₂ : ℤ := sL + (((R + 1) * k : ℕ) : ℤ)
    let u₁ : Fin k → A := fun j ↦ x (k₁ + (j.1 : ℤ))
    let u₂ : Fin k → A := fun j ↦ x (k₂ + (j.1 : ℤ))
    obtain ⟨d₁, hd₁, hs₁⟩ := isStronglyBlockingWord_agrees_across_rules hf (hblock u₁)
    obtain ⟨d₂, hd₂, hs₂⟩ := isStronglyBlockingWord_agrees_across_rules hf (hblock u₂)
    have hwalls := two_walls_agrees_across (H₁ := H) (H₂ := H_unif) (r := f.radius)
      (x₁ := x) (x₂ := x)
      (a := k₁ + (d₁ : ℤ)) (b := k₂ + (d₂ : ℤ))
      (fun j hj1 hj2 ↦ by
        have hltM : j < sL + (M : ℤ) := by
          have hmul : (((R + 1) * k : ℕ) : ℤ) + (k : ℤ) = (((R + 2) * k : ℕ) : ℤ) := by
            push_cast; ring
          omega
        exact ⟨hH_left j hltM, by rw [hH_left j hltM]⟩)
      (fun _ _ _ ↦ rfl)
      (fun t' j hj1 hj2 ↦ by
        have hij : j = k₁ + (d₁ : ℤ) +
            ((⟨(j - (k₁ + (d₁ : ℤ))).natAbs, by omega⟩ : Fin f.radius).1 : ℤ) := by
          dsimp only; omega
        rw [hij]
        refine hs₁ H H_unif k₁ k₁ (fun s : Fin k ↦ hH_left (k₁ + (s.1 : ℤ)) ?_)
          (fun _ ↦ rfl) x x ((mem_cylinder_iff).mpr fun _ ↦ rfl)
          ((mem_cylinder_iff).mpr fun _ ↦ rfl)
          t' ⟨(j - (k₁ + (d₁ : ℤ))).natAbs, by omega⟩
        have hkm : (0 : ℤ) ≤ (((m + 2) * k : ℕ) : ℤ) := Int.natCast_nonneg _
        have hMk : (k : ℤ) ≤ (M : ℤ) :=
          Int.ofNat_le.mpr (Nat.le_mul_of_pos_left k (by omega))
        have hs : (s.1 : ℤ) < (k : ℤ) := Int.ofNat_lt.mpr s.2
        have hk₁_le : k₁ ≤ sL := by dsimp only [k₁]; omega
        omega)
      (fun t' j hj1 hj2 ↦ by
        have hij : j = k₂ + (d₂ : ℤ) +
            ((⟨(j - (k₂ + (d₂ : ℤ))).natAbs, by omega⟩ : Fin f.radius).1 : ℤ) := by
          dsimp only; omega
        rw [hij]
        refine hs₂ H H_unif k₂ k₂ (fun s : Fin k ↦ hH_left (k₂ + (s.1 : ℤ)) ?_)
          (fun _ ↦ rfl) x x ((mem_cylinder_iff).mpr fun _ ↦ rfl)
          ((mem_cylinder_iff).mpr fun _ ↦ rfl)
          t' ⟨(j - (k₂ + (d₂ : ℤ))).natAbs, by omega⟩
        have hmul : (((R + 1) * k : ℕ) : ℤ) + (k : ℤ) = (((R + 2) * k : ℕ) : ℤ) := by
          push_cast; ring
        omega)
    have hlow : k₁ + (d₁ : ℤ) ≤ i := by
      have hlt : (sL + (R : ℤ) - i).natAbs < (m + 1) * k := by
        have hdm := Nat.div_add_mod (sL + (R : ℤ) - i).natAbs k
        have hmod := Nat.mod_lt (sL + (R : ℤ) - i).natAbs hk_pos
        rw [Nat.mul_comm] at hdm
        dsimp [m]
        nlinarith
      have habs : ((sL + (R : ℤ) - i).natAbs : ℤ) = sL + (R : ℤ) - i :=
        Int.natAbs_of_nonneg (by omega)
      have hcast : sL + (R : ℤ) - i < (((m + 1) * k : ℕ) : ℤ) := by
        rw [← habs]
        exact Int.ofNat_lt.mpr hlt
      have hmul : (((m + 2) * k : ℕ) : ℤ) = (((m + 1) * k : ℕ) : ℤ) + (k : ℤ) := by
        push_cast; ring
      dsimp only [k₁]
      omega
    have hhigh : i < k₂ + (d₂ : ℤ) + (f.radius : ℤ) := by
      have hRk : R < (R + 1) * k := by nlinarith
      have hcast : (R : ℤ) < (((R + 1) * k : ℕ) : ℤ) := Int.ofNat_lt.mpr hRk
      omega
    exact hwalls t i hlow hhigh
  refine ultimatelyPeriodic_of_agree_outside_finset H (caGlobalRule f) hp hpq
    (Finset.Ico (sL + (R : ℤ)) (sR + (k : ℤ))) fun x t i hi ↦ ?_
  rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hi
  rcases hi with hi | hi
  · exact h_left x t i hi
  · exact h_right x t i hi

/-- Kůrka's theorem and its non-uniform extension: for a cellular automaton `f` of positive radius
over a finite discrete alphabet, equicontinuity of `caGlobalRule f`, existence of `k > 0` such
that all words of length `k` are strongly `f.radius`-blocking, and ultimate periodicity of every
`dν-CA` with default rule `f` are equivalent. -/
theorem kurka_stronglyBlocking_dnuCA_tfae {A : Type*} [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] (f : LocalRule A) (hf : 0 < f.radius) :
    let _ := cantorMetricSpace A
    List.TFAE [
      IsEquicontinuous (caGlobalRule f),
      ∃ k : ℕ, 0 < k ∧ ∀ u : Fin k → A, IsStronglyBlockingWord f f.radius u,
      ∀ H : NonUniformCA A, (∃ k : ℕ, IsDNUCAWith H k f) → IsUltimatelyPeriodic H.globalRule
    ] := by
  let _ := cantorMetricSpace A
  dsimp only
  tfae_have 1 → 2 := by
    intro heq
    have hca_iff := ca_equicontinuous_iff_isUltimatelyPeriodic f
    dsimp only at hca_iff
    obtain ⟨p, q, hp, hpq⟩ := isUltimatelyPeriodic_iff.mp (hca_iff.mp heq)
    let k : ℕ := (2 * q + 2 * p + 1) * f.radius
    refine ⟨k, Nat.mul_pos (by omega) hf, fun u ↦ ⟨hf, Nat.le_mul_of_pos_left f.radius (by omega),
      (q + p) * f.radius, ?_, fun H hloc x y hx hy n j ↦ ?_⟩⟩
    · calc (q + p) * f.radius + f.radius = (q + p + 1) * f.radius := by ring
        _ ≤ (2 * q + 2 * p + 1) * f.radius := Nat.mul_le_mul_right f.radius (by omega)
    · let m : ℤ := (((q + p) * f.radius : ℕ) : ℤ) + (j.1 : ℤ)
      have hseq_per : ∀ (z : ℤ → A) (i : ℕ),
          H.globalRule^[i + (p + q)] z m = H.globalRule^[i + q] z m := by
        intro z i
        let zi := H.globalRule^[i] z
        have h1 : H.globalRule^[p + q] zi m = (caGlobalRule f)^[p + q] zi m := by
          refine iterate_eq_ca_on_interior f k H hloc zi (p + q) ?_ ?_
          · have hle : (p + q) * f.radius ≤ (q + p) * f.radius + j.1 := by
              rw [Nat.add_comm p q]
              omega
            have hcast := Int.ofNat_le.mpr hle
            push_cast [m] at hcast ⊢
            exact hcast
          · have hlt : (q + p) * f.radius + j.1 + (p + q) * f.radius <
                (2 * q + 2 * p + 1) * f.radius := by
              have hj := j.2
              nlinarith
            have hcast := Int.ofNat_lt.mpr hlt
            push_cast [m, k] at hcast ⊢
            exact hcast
        have h2 : H.globalRule^[q] zi m = (caGlobalRule f)^[q] zi m := by
          refine iterate_eq_ca_on_interior f k H hloc zi q ?_ ?_
          · have hle : q * f.radius ≤ (q + p) * f.radius + j.1 := by nlinarith
            have hcast := Int.ofNat_le.mpr hle
            push_cast [m] at hcast ⊢
            exact hcast
          · have hlt : (q + p) * f.radius + j.1 + q * f.radius <
                (2 * q + 2 * p + 1) * f.radius := by
              have hj := j.2
              nlinarith
            have hcast := Int.ofNat_lt.mpr hlt
            push_cast [m, k] at hcast ⊢
            exact hcast
        have hlhs : H.globalRule^[i + (p + q)] z m = H.globalRule^[p + q] zi m := by
          rw [Nat.add_comm i (p + q), Function.iterate_add_apply]
        have hrhs : H.globalRule^[i + q] z m = H.globalRule^[q] zi m := by
          rw [Nat.add_comm i q, Function.iterate_add_apply]
        rw [hlhs, hrhs, h1, h2, hpq zi]
      let n₀ : ℕ := reduceSeqIdx p q n
      have hn₀ : n₀ ≤ p + q := reduceSeqIdx_le hp
      rw [seq_reduceSeqIdx (fun t ↦ H.globalRule^[t] x m) (hseq_per x) n,
        seq_reduceSeqIdx (fun t ↦ H.globalRule^[t] y m) (hseq_per y) n]
      have hlow : ((n₀ * f.radius : ℕ) : ℤ) ≤ m := by
        have hle : n₀ * f.radius ≤ (q + p) * f.radius + j.1 := by
          have hmul : n₀ * f.radius ≤ (p + q) * f.radius := Nat.mul_le_mul_right f.radius hn₀
          rw [Nat.add_comm p q] at hmul
          omega
        have hcast := Int.ofNat_le.mpr hle
        push_cast [m] at hcast ⊢
        exact hcast
      have hhigh : m + ((n₀ * f.radius : ℕ) : ℤ) < (k : ℤ) := by
        have hlt : (q + p) * f.radius + j.1 + n₀ * f.radius <
            (2 * q + 2 * p + 1) * f.radius := by
          have hmul : n₀ * f.radius ≤ (p + q) * f.radius := Nat.mul_le_mul_right f.radius hn₀
          have hj := j.2
          nlinarith
        have hcast := Int.ofNat_lt.mpr hlt
        push_cast [m, k] at hcast ⊢
        exact hcast
      rw [iterate_eq_ca_on_interior f k H hloc x n₀ hlow hhigh,
        iterate_eq_ca_on_interior f k H hloc y n₀ hlow hhigh]
      let H_unif : NonUniformCA A := ⟨fun _ ↦ f⟩
      have hglob : H_unif.globalRule = caGlobalRule f := rfl
      rw [← hglob]
      refine rnuCA_iterate_apply_congr_of_le H_unif f.radius (fun _ ↦ le_rfl) n₀
        fun s hs1 hs2 ↦ ?_
      have hsk : 0 ≤ s ∧ s < (k : ℤ) := by
        have h0 : 0 ≤ m - ((n₀ * f.radius : ℕ) : ℤ) := by omega
        omega
      have hs_fin : s = ((⟨s.natAbs, by omega⟩ : Fin k).1 : ℤ) := by dsimp only; omega
      rw [hs_fin]
      have hx' := (mem_cylinder_iff.mp hx) ⟨s.natAbs, by omega⟩
      have hy' := (mem_cylinder_iff.mp hy) ⟨s.natAbs, by omega⟩
      rw [zero_add] at hx' hy'
      exact hx'.trans hy'.symm
  tfae_have 2 → 3 := by
    rintro ⟨k, _, hblock⟩ H ⟨K, hDNU⟩
    exact dnuCA_isUltimatelyPeriodic_of_forall_stronglyBlockingWord f hf k hblock H K hDNU
  tfae_have 3 → 1 := by
    intro h3
    have hca_iff := ca_equicontinuous_iff_isUltimatelyPeriodic f
    dsimp only at hca_iff
    rw [hca_iff]
    exact h3 ⟨fun _ ↦ f⟩ ⟨0, fun _ _ ↦ rfl⟩
  tfae_finish

/-- For any equicontinuous cellular automaton `f : LocalRule A` over a finite discrete alphabet,
there exists `k > 0` such that every `rν-CA` `H` that is `k`-compatible with `f` is
equicontinuous (with `k` chosen so that all words of length `k` are strongly `f.radius`-blocking
whenever `0 < f.radius`). -/
theorem equicontinuous_of_ca_isEquicontinuous_of_isNCompatible
    {A : Type*} [Finite A] [TopologicalSpace A] [DiscreteTopology A] (f : LocalRule A)
    (heq :
      let _ := cantorMetricSpace A
      IsEquicontinuous (caGlobalRule f)) :
    let _ := cantorMetricSpace A
    ∃ k : ℕ, 0 < k ∧ ∀ H : NonUniformCA A,
      IsNCompatible H k f → IsEquicontinuous H.globalRule := by
  let _ := cantorMetricSpace A
  dsimp only at heq ⊢
  by_cases hf : 0 < f.radius
  · have htfae := kurka_stronglyBlocking_dnuCA_tfae f hf
    dsimp only at htfae
    have h12 := htfae.out 1 2
    obtain ⟨k, hk_pos, hk⟩ := h12.mp heq
    exact ⟨k, hk_pos, fun H hH ↦
      equicontinuous_of_forall_isStronglyBlockingWord_of_isNCompatible hk hH⟩
  · have hf0 : f.radius = 0 := by omega
    refine ⟨1, Nat.one_pos, fun H hH ↦ ?_⟩
    obtain ⟨hHrad, _⟩ := isNCompatible_iff.mp hH
    rw [isEquicontinuous_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε one_half_lt_one
    refine ⟨(1 / 2 : ℝ) ^ m, by positivity, fun x y hxy t ↦ ?_⟩
    rw [cantorMetricSpace_dist] at hxy ⊢
    have hxy' := cantorDist_lt_pow_half_iff.mp hxy
    refine (cantorDist_lt_pow_half_iff.mpr fun i hi ↦ ?_).trans hm
    refine rnuCA_iterate_apply_congr_of_le H 0
      (fun j ↦ by rw [isRNUCAWith_iff.mp hHrad j, hf0]) t fun j hj1 hj2 ↦ ?_
    have hji : j = i := by simp at hj1 hj2; omega
    rw [hji]
    exact hxy' i hi

private lemma dnuCA_isUltimatelyPeriodic_of_radius_zero
    {A : Type*} [Finite A] (f : LocalRule A) (hf : f.radius = 0)
    {p q : ℕ} (hp : 0 < p) (hpq : ∀ x : ℤ → A, (caGlobalRule f)^[p + q] x = (caGlobalRule f)^[q] x)
    (H : NonUniformCA A) (K : ℕ) (hDNU : IsDNUCAWith H K f) :
    IsUltimatelyPeriodic H.globalRule := by
  have h_outside : ∀ x : ℤ → A, ∀ t : ℕ, ∀ i : ℤ, (K : ℤ) < |i| →
      H.globalRule^[t] x i = (caGlobalRule f)^[t] x i := by
    intro x t
    induction t with
    | zero => intro _ _; simp
    | succ t ih =>
      intro i hi
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        NonUniformCA.globalRule_apply, caGlobalRule_apply]
      have hH : H.localRule i = f := isDNUCAWith_iff.mp hDNU i hi
      rw [hH]
      congr 1
      funext m
      simp only [Dynamics.twoSidedWindow_apply]
      have hm : (m.1 : ℤ) = 0 := by have := m.2; omega
      rw [hm, hf]
      simp only [CharP.cast_eq_zero, sub_zero, add_zero]
      exact ih i hi
  refine ultimatelyPeriodic_of_agree_outside_finset H (caGlobalRule f) hp hpq
    (Finset.Icc (-(K : ℤ)) (K : ℤ)) fun x t i hi ↦ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
  refine h_outside x t i ?_
  rcases hi with hi | hi
  · rw [abs_of_neg (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega

/-- Equivalence between equicontinuity of `caGlobalRule f` and ultimate periodicity of every
`dν-CA` with default rule `f`, valid for any radius `f.radius : ℕ` (including `0`). -/
theorem ca_equicontinuous_iff_forall_dnuCA_isUltimatelyPeriodic
    {A : Type*} [Finite A] [TopologicalSpace A] [DiscreteTopology A] (f : LocalRule A) :
    let _ := cantorMetricSpace A
    IsEquicontinuous (caGlobalRule f) ↔
      ∀ H : NonUniformCA A, (∃ k : ℕ, IsDNUCAWith H k f) → IsUltimatelyPeriodic H.globalRule := by
  let _ := cantorMetricSpace A
  dsimp only
  refine ⟨fun heq H ⟨K, hDNU⟩ ↦ ?_, fun h3 ↦ ?_⟩
  · by_cases hf : 0 < f.radius
    · have htfae := kurka_stronglyBlocking_dnuCA_tfae f hf
      dsimp only at htfae
      have h13 := htfae.out 1 3
      exact h13.mp heq H ⟨K, hDNU⟩
    · have hf0 : f.radius = 0 := by omega
      have hca_iff := ca_equicontinuous_iff_isUltimatelyPeriodic f
      dsimp only at hca_iff
      obtain ⟨p, q, hp, hpq⟩ := isUltimatelyPeriodic_iff.mp (hca_iff.mp heq)
      exact dnuCA_isUltimatelyPeriodic_of_radius_zero f hf0 hp hpq H K hDNU
  · have hca_iff := ca_equicontinuous_iff_isUltimatelyPeriodic f
    dsimp only at hca_iff
    rw [hca_iff]
    exact h3 ⟨fun _ ↦ f⟩ ⟨0, fun _ _ ↦ rfl⟩

/-- Counterexample showing that `0 < f.radius` cannot be omitted from the strongly blocking word
condition in `kurka_stronglyBlocking_dnuCA_tfae`: for the radius-`0` constant rule on `Fin 2`,
`caGlobalRule f` is equicontinuous and every `dν-CA` with default rule `f` is ultimately
periodic, yet no word is strongly `0`-blocking. -/
theorem kurka_stronglyBlocking_radius_zero_counterexample :
    let _ := cantorMetricSpace (Fin 2)
    let f : LocalRule (Fin 2) := ⟨0, fun _ ↦ 0⟩
    f.radius = 0 ∧
      IsEquicontinuous (caGlobalRule f) ∧
      (∀ H : NonUniformCA (Fin 2),
        (∃ k : ℕ, IsDNUCAWith H k f) → IsUltimatelyPeriodic H.globalRule) ∧
      ¬ (∃ k : ℕ, 0 < k ∧ ∀ u : Fin k → Fin 2, IsStronglyBlockingWord f f.radius u) := by
  let _ := cantorMetricSpace (Fin 2)
  let f : LocalRule (Fin 2) := ⟨0, fun _ ↦ 0⟩
  have heq : IsEquicontinuous (caGlobalRule f) := by
    have hca_iff := ca_equicontinuous_iff_isUltimatelyPeriodic f
    dsimp only at hca_iff
    rw [hca_iff, isUltimatelyPeriodic_iff]
    refine ⟨1, 1, Nat.one_pos, fun x ↦ funext fun i ↦ ?_⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, caGlobalRule_apply, f]
  refine ⟨rfl, heq, (ca_equicontinuous_iff_forall_dnuCA_isUltimatelyPeriodic f).mp heq, ?_⟩
  rintro ⟨k, hk, hu⟩
  obtain ⟨hpos, _⟩ := hu (fun _ ↦ 0)
  exact Nat.not_lt_zero 0 hpos

end EquicontinuityTheorems

end Papers.arxiv_1107_5228

end
