module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changjiang Zhu, "Integral Solutions to Linear Indeterminate Equation", arXiv:1103.1418v1
(2011-03-07, https://arxiv.org/abs/1103.1418v1). Original paper copyright (c) 2011
Changjiang Zhu, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1103_1418.Defs

import Mathlib.FieldTheory.Finite.Basic

/-!
# Euler's Lemma and Two-Variable Linear Indeterminate Equations

This module proves Euler's divisibility lemma (`Lemma 2.1`, equations `(2.1)` and `(2.2)`) and the
complete two-variable parametric characterization (`Lemma 2.2`, equations `(2.3)`-`(2.5)`) for
$a x + b y = c$, following Section 2 of Changjiang Zhu, *Integral Solutions to Linear Indeterminate
Equation* (`arXiv:1103.1418v1`).

## Main declarations

- `Int.euler_lemma_dvd_left`, `Int.euler_lemma_dvd_right`, `Int.euler_lemma`: Euler's lemma
  for coprime integers `Int.gcd a b = 1`: `b ∣ 1 - a ^ Nat.totient b.natAbs` and
  `a ∣ 1 - b ^ Nat.totient a.natAbs`.
- `Int.twoVarEulerSolA_eq`, `Int.twoVar_sol_iff_twoVarEulerSolA`,
  `Int.twoVar_sol_iff_existsUnique_twoVarEulerSolA`: soundness, completeness, and uniqueness of the
  first two-variable parametric family (2.4).
- `Int.twoVarEulerSolB_eq`, `Int.twoVar_sol_iff_twoVarEulerSolB`,
  `Int.twoVar_sol_iff_existsUnique_twoVarEulerSolB`: soundness, completeness, and uniqueness of the
  second two-variable parametric family (2.5).
- `Int.twoVar_lemma`: combined statement of Lemma 2.2 covering both parametric representations (2.4)
  and (2.5).

## Source correspondence

All declarations are placed inside `namespace Papers.arxiv_1103_1418` (`Int.*`).

- `main.tex` (`arXiv:1103.1418v1`, 2011-03-07):
  - Section 2, `Lemma 2.1`, `(2.1)`, `(2.2)`: `Int.euler_lemma_dvd_left`,
    `Int.euler_lemma_dvd_right`, `Int.euler_lemma`.
  - Section 2, `Lemma 2.2`, `(2.3)`, `(2.4)`, `(2.5)`: `Int.twoVarEulerSolA_eq`,
    `Int.twoVar_sol_iff_twoVarEulerSolA`, `Int.twoVarEulerSolB_eq`,
    `Int.twoVar_sol_iff_twoVarEulerSolB`, `Int.twoVar_lemma`.
-/

public section

namespace Papers.arxiv_1103_1418

namespace Int

section EulersLemma

/-- For coprime integers `Int.gcd a b = 1`, `b` divides `1 - a ^ Nat.totient b.natAbs`. -/
theorem euler_lemma_dvd_left {a b : ℤ} (h : Int.gcd a b = 1) :
    b ∣ 1 - a ^ Nat.totient b.natAbs := by
  have hbez : (1 : ℤ) = a * a.gcdA b + b * a.gcdB b := by
    have := Int.gcd_eq_gcd_ab a b
    rwa [h] at this
  have hzb : (b : ZMod b.natAbs) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd b b.natAbs).mpr (Int.natAbs_dvd.mpr dvd_rfl)
  have hinv : (a : ZMod b.natAbs) * (a.gcdA b : ZMod b.natAbs) = 1 := by
    have hcast := congrArg (Int.cast : ℤ → ZMod b.natAbs) hbez
    simpa [hzb] using hcast.symm
  let u : (ZMod b.natAbs)ˣ := ⟨(a : ZMod b.natAbs), (a.gcdA b : ZMod b.natAbs), hinv, by
    rw [mul_comm]; exact hinv⟩
  have hpow : (a : ZMod b.natAbs) ^ Nat.totient b.natAbs = 1 := by
    change (u : ZMod b.natAbs) ^ Nat.totient b.natAbs = 1
    rw [← Units.val_pow_eq_pow_val, ZMod.pow_totient, Units.val_one]
  have hzero : ((1 - a ^ Nat.totient b.natAbs : ℤ) : ZMod b.natAbs) = 0 := by
    simp [hpow]
  exact Int.natAbs_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ b.natAbs).mp hzero)

/-- For coprime integers `Int.gcd a b = 1`, `a` divides `1 - b ^ Nat.totient a.natAbs`. -/
theorem euler_lemma_dvd_right {a b : ℤ} (h : Int.gcd a b = 1) :
    a ∣ 1 - b ^ Nat.totient a.natAbs :=
  euler_lemma_dvd_left (by rwa [Int.gcd_comm])

/-- Mutual Euler divisibility for coprime integers: if `Int.gcd a b = 1`, then both
`b ∣ 1 - a ^ Nat.totient b.natAbs` and `a ∣ 1 - b ^ Nat.totient a.natAbs` hold. -/
theorem euler_lemma {a b : ℤ} (h : Int.gcd a b = 1) :
    b ∣ 1 - a ^ Nat.totient b.natAbs ∧ a ∣ 1 - b ^ Nat.totient a.natAbs :=
  ⟨euler_lemma_dvd_left h, euler_lemma_dvd_right h⟩

end EulersLemma

section TwoVariable

private lemma twoVar_base_identities {a b c : ℤ} (hb : b ≠ 0) (hdvd : (Int.gcd a b : ℤ) ∣ c) :
    let d : ℤ := (Int.gcd a b : ℤ)
    let a₀ := a / d
    let b₀ := b / d
    let c₀ := c / d
    d ≠ 0 ∧ b₀ ≠ 0 ∧ d * a₀ = a ∧ d * b₀ = b ∧ d * c₀ = c ∧
      Int.gcd a₀ b₀ = 1 ∧ 1 ≤ Nat.totient b₀.natAbs ∧
      b₀ ∣ 1 - a₀ ^ Nat.totient b₀.natAbs := by
  have hgpos : 0 < Int.gcd a b := Int.gcd_pos_of_ne_zero_right a hb
  have hd_ne : (Int.gcd a b : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hgpos.ne'
  have hda : (Int.gcd a b : ℤ) * (a / (Int.gcd a b : ℤ)) = a :=
    Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)
  have hdb : (Int.gcd a b : ℤ) * (b / (Int.gcd a b : ℤ)) = b :=
    Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)
  have hdc : (Int.gcd a b : ℤ) * (c / (Int.gcd a b : ℤ)) = c := Int.mul_ediv_cancel' hdvd
  have hb0_ne : b / (Int.gcd a b : ℤ) ≠ 0 := fun h ↦ hb (by simpa [h] using hdb.symm)
  have hcop : Int.gcd (a / (Int.gcd a b : ℤ)) (b / (Int.gcd a b : ℤ)) = 1 :=
    Int.gcd_ediv_gcd_ediv_gcd hgpos
  have htot : 1 ≤ Nat.totient (b / (Int.gcd a b : ℤ)).natAbs :=
    Nat.totient_pos.mpr (Int.natAbs_pos.mpr hb0_ne)
  exact ⟨hd_ne, hb0_ne, hda, hdb, hdc, hcop, htot, euler_lemma_dvd_left hcop⟩

/-- Soundness of `Int.twoVarEulerSolA`: when `b ≠ 0` and `(Int.gcd a b : ℤ) ∣ c`, every pair
`(x, y) = Int.twoVarEulerSolA a b c t` satisfies `a * x + b * y = c`. -/
theorem twoVarEulerSolA_eq {a b c : ℤ} (hb : b ≠ 0) (hdvd : (Int.gcd a b : ℤ) ∣ c) (t : ℤ) :
    a * (twoVarEulerSolA a b c t).1 + b * (twoVarEulerSolA a b c t).2 = c := by
  obtain ⟨_, _, hda, hdb, hdc, _, htot, hdvd_pow⟩ := twoVar_base_identities hb hdvd
  set d : ℤ := (Int.gcd a b : ℤ)
  set a₀ := a / d
  set b₀ := b / d
  set c₀ := c / d
  set φb := Nat.totient b₀.natAbs
  have hpow : a₀ * a₀ ^ (φb - 1) = a₀ ^ φb := by
    conv_rhs => rw [← Nat.sub_add_cancel htot, pow_succ']
  have hquot : b₀ * ((1 - a₀ ^ φb) / b₀) = 1 - a₀ ^ φb := Int.mul_ediv_cancel' hdvd_pow
  change a * (c₀ * a₀ ^ (φb - 1) + b₀ * t) + b * (c₀ * ((1 - a₀ ^ φb) / b₀) - a₀ * t) = c
  calc a * (c₀ * a₀ ^ (φb - 1) + b₀ * t) + b * (c₀ * ((1 - a₀ ^ φb) / b₀) - a₀ * t)
      = (d * a₀) * (c₀ * a₀ ^ (φb - 1) + b₀ * t) +
          (d * b₀) * (c₀ * ((1 - a₀ ^ φb) / b₀) - a₀ * t) := by rw [hda, hdb]
    _ = d * (c₀ * (a₀ * a₀ ^ (φb - 1)) + c₀ * (b₀ * ((1 - a₀ ^ φb) / b₀))) := by ring
    _ = d * (c₀ * a₀ ^ φb + c₀ * (1 - a₀ ^ φb)) := by rw [hpow, hquot]
    _ = d * c₀ := by ring
    _ = c := hdc

/-- Uniqueness characterization for `Int.twoVarEulerSolA`: when `b ≠ 0` and
`(Int.gcd a b : ℤ) ∣ c`, an integer pair `(x, y)` solves `a * x + b * y = c` if and only if there
exists a unique `t : ℤ` with `(x, y) = Int.twoVarEulerSolA a b c t`. -/
theorem twoVar_sol_iff_existsUnique_twoVarEulerSolA {a b c x y : ℤ} (hb : b ≠ 0)
    (hdvd : (Int.gcd a b : ℤ) ∣ c) :
    a * x + b * y = c ↔ ∃! t : ℤ, (x, y) = twoVarEulerSolA a b c t := by
  constructor
  · intro hxy
    obtain ⟨hd_ne, hb0_ne, hda, hdb, hdc, hcop, _, _⟩ := twoVar_base_identities hb hdvd
    set d : ℤ := (Int.gcd a b : ℤ)
    set a₀ := a / d
    set b₀ := b / d
    set c₀ := c / d
    set x₀ := (twoVarEulerSolA a b c 0).1
    set y₀ := (twoVarEulerSolA a b c 0).2
    have hp0 : a * x₀ + b * y₀ = c := twoVarEulerSolA_eq hb hdvd 0
    have hdiff_d : d * (a₀ * (x - x₀) + b₀ * (y - y₀)) = 0 := by
      calc d * (a₀ * (x - x₀) + b₀ * (y - y₀))
          = (d * a₀) * x + (d * b₀) * y - ((d * a₀) * x₀ + (d * b₀) * y₀) := by ring
        _ = (a * x + b * y) - (a * x₀ + b * y₀) := by rw [hda, hdb]
        _ = c - c := by rw [hxy, hp0]
        _ = 0 := sub_self c
    have hdiff : a₀ * (x - x₀) + b₀ * (y - y₀) = 0 := (mul_eq_zero.mp hdiff_d).resolve_left hd_ne
    have hbdvd : b₀ ∣ a₀ * (x - x₀) := ⟨-(y - y₀), by linear_combination hdiff⟩
    have hbdvd_x : b₀ ∣ x - x₀ :=
      Int.dvd_of_dvd_mul_right_of_gcd_one hbdvd (by rw [Int.gcd_comm]; exact hcop)
    obtain ⟨t, ht⟩ := hbdvd_x
    have hx₀_eq : x₀ = c₀ * a₀ ^ (Nat.totient b₀.natAbs - 1) := by
      change c₀ * a₀ ^ (Nat.totient b₀.natAbs - 1) + b₀ * 0 = _
      ring
    have hy₀_eq : y₀ = c₀ * ((1 - a₀ ^ Nat.totient b₀.natAbs) / b₀) := by
      change c₀ * ((1 - a₀ ^ Nat.totient b₀.natAbs) / b₀) - a₀ * 0 = _
      ring
    have hx_eq : x = (twoVarEulerSolA a b c t).1 := by
      change x = c₀ * a₀ ^ (Nat.totient b₀.natAbs - 1) + b₀ * t
      linarith
    have hy_diff : b₀ * (a₀ * t + (y - y₀)) = 0 := by
      calc b₀ * (a₀ * t + (y - y₀))
          = a₀ * (b₀ * t) + b₀ * (y - y₀) := by ring
        _ = a₀ * (x - x₀) + b₀ * (y - y₀) := by rw [← ht]
        _ = 0 := hdiff
    have hy0_eq : a₀ * t + (y - y₀) = 0 := (mul_eq_zero.mp hy_diff).resolve_left hb0_ne
    have hy_eq : y = (twoVarEulerSolA a b c t).2 := by
      change y = c₀ * ((1 - a₀ ^ Nat.totient b₀.natAbs) / b₀) - a₀ * t
      linarith
    refine ⟨t, Prod.ext hx_eq hy_eq, fun t' ht' ↦ ?_⟩
    have hfst := congrArg Prod.fst ht'
    change x = c₀ * a₀ ^ (Nat.totient b₀.natAbs - 1) + b₀ * t' at hfst
    have hmul : b₀ * t = b₀ * t' := by
      have hx_lhs : x = c₀ * a₀ ^ (Nat.totient b₀.natAbs - 1) + b₀ * t := hx_eq
      linarith
    exact (mul_left_cancel₀ hb0_ne hmul).symm
  · rintro ⟨t, hpair, -⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact twoVarEulerSolA_eq hb hdvd t

/-- First two-variable Euler-totient characterization: when `b ≠ 0` and `(Int.gcd a b : ℤ) ∣ c`,
`a * x + b * y = c` if and only if there exists `t : ℤ` such that
`(x, y) = Int.twoVarEulerSolA a b c t`. -/
theorem twoVar_sol_iff_twoVarEulerSolA {a b c x y : ℤ} (hb : b ≠ 0)
    (hdvd : (Int.gcd a b : ℤ) ∣ c) :
    a * x + b * y = c ↔ ∃ t : ℤ, (x, y) = twoVarEulerSolA a b c t := by
  rw [twoVar_sol_iff_existsUnique_twoVarEulerSolA hb hdvd]
  exact ⟨fun ⟨t, ht, _⟩ ↦ ⟨t, ht⟩, fun ⟨t, ht⟩ ↦
    (twoVar_sol_iff_existsUnique_twoVarEulerSolA hb hdvd).mp (by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht
      exact twoVarEulerSolA_eq hb hdvd t)⟩

private lemma twoVarEulerSolB_eq_swap_twoVarEulerSolA (a b c t : ℤ) :
    twoVarEulerSolB a b c t =
      ((twoVarEulerSolA b a c t).2, (twoVarEulerSolA b a c t).1) := by
  simp only [twoVarEulerSolB_def, twoVarEulerSolA_fst, twoVarEulerSolA_snd, Int.gcd_comm a b]

/-- Soundness of `Int.twoVarEulerSolB`: when `a ≠ 0` and `(Int.gcd a b : ℤ) ∣ c`, every pair
`(x, y) = Int.twoVarEulerSolB a b c t` satisfies `a * x + b * y = c`. -/
theorem twoVarEulerSolB_eq {a b c : ℤ} (ha : a ≠ 0) (hdvd : (Int.gcd a b : ℤ) ∣ c) (t : ℤ) :
    a * (twoVarEulerSolB a b c t).1 + b * (twoVarEulerSolB a b c t).2 = c := by
  rw [twoVarEulerSolB_eq_swap_twoVarEulerSolA]
  have hdvd' : (Int.gcd b a : ℤ) ∣ c := by rwa [Int.gcd_comm]
  have h := twoVarEulerSolA_eq ha hdvd' t
  linarith

/-- Uniqueness characterization for `Int.twoVarEulerSolB`: when `a ≠ 0` and
`(Int.gcd a b : ℤ) ∣ c`, an integer pair `(x, y)` solves `a * x + b * y = c` if and only if there
exists a unique `t : ℤ` with `(x, y) = Int.twoVarEulerSolB a b c t`. -/
theorem twoVar_sol_iff_existsUnique_twoVarEulerSolB {a b c x y : ℤ} (ha : a ≠ 0)
    (hdvd : (Int.gcd a b : ℤ) ∣ c) :
    a * x + b * y = c ↔ ∃! t : ℤ, (x, y) = twoVarEulerSolB a b c t := by
  have hdvd' : (Int.gcd b a : ℤ) ∣ c := by rwa [Int.gcd_comm]
  have hswap : a * x + b * y = c ↔ b * y + a * x = c := by constructor <;> intro h <;> linarith
  rw [hswap, twoVar_sol_iff_existsUnique_twoVarEulerSolA ha hdvd']
  constructor
  · rintro ⟨t, ht, huniq⟩
    refine ⟨t, ?_, fun t' ht' ↦ huniq t' ?_⟩
    · dsimp only
      rw [twoVarEulerSolB_eq_swap_twoVarEulerSolA]
      exact Prod.ext (congrArg Prod.snd ht) (congrArg Prod.fst ht)
    · dsimp only at ht' ⊢
      rw [twoVarEulerSolB_eq_swap_twoVarEulerSolA] at ht'
      exact Prod.ext (congrArg Prod.snd ht') (congrArg Prod.fst ht')
  · rintro ⟨t, ht, huniq⟩
    refine ⟨t, ?_, fun t' ht' ↦ huniq t' ?_⟩
    · dsimp only at ht ⊢
      rw [twoVarEulerSolB_eq_swap_twoVarEulerSolA] at ht
      exact Prod.ext (congrArg Prod.snd ht) (congrArg Prod.fst ht)
    · dsimp only at ht' ⊢
      rw [twoVarEulerSolB_eq_swap_twoVarEulerSolA]
      exact Prod.ext (congrArg Prod.snd ht') (congrArg Prod.fst ht')

/-- Second two-variable Euler-totient characterization: when `a ≠ 0` and `(Int.gcd a b : ℤ) ∣ c`,
`a * x + b * y = c` if and only if there exists `t : ℤ` such that
`(x, y) = Int.twoVarEulerSolB a b c t`. -/
theorem twoVar_sol_iff_twoVarEulerSolB {a b c x y : ℤ} (ha : a ≠ 0)
    (hdvd : (Int.gcd a b : ℤ) ∣ c) :
    a * x + b * y = c ↔ ∃ t : ℤ, (x, y) = twoVarEulerSolB a b c t := by
  rw [twoVar_sol_iff_existsUnique_twoVarEulerSolB ha hdvd]
  exact ⟨fun ⟨t, ht, _⟩ ↦ ⟨t, ht⟩, fun ⟨t, ht⟩ ↦
    (twoVar_sol_iff_existsUnique_twoVarEulerSolB ha hdvd).mp (by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht
      exact twoVarEulerSolB_eq ha hdvd t)⟩

/-- Combined two-variable Euler-totient theorem: for nonzero coefficients `a ≠ 0` and `b ≠ 0` with
`(Int.gcd a b : ℤ) ∣ c`, all integer solutions `(x, y)` to `a * x + b * y = c` are equivalently
parametrized by `Int.twoVarEulerSolA a b c t` and by `Int.twoVarEulerSolB a b c t`. -/
theorem twoVar_lemma {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hdvd : (Int.gcd a b : ℤ) ∣ c) :
    (∀ x y : ℤ, a * x + b * y = c ↔ ∃ t : ℤ, (x, y) = twoVarEulerSolA a b c t) ∧
      (∀ x y : ℤ, a * x + b * y = c ↔ ∃ t : ℤ, (x, y) = twoVarEulerSolB a b c t) :=
  ⟨fun _ _ ↦ twoVar_sol_iff_twoVarEulerSolA hb hdvd,
    fun _ _ ↦ twoVar_sol_iff_twoVarEulerSolB ha hdvd⟩

end TwoVariable

end Int

end Papers.arxiv_1103_1418
