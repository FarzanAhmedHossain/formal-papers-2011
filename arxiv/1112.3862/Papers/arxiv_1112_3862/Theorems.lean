module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantine Zelator, "Five Exponential
   Diophantine Equations and Mayhem Problem M429", arXiv:1112.3862 (v1),
   https://arxiv.org/abs/1112.3862. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1112_3862.Equations

import Mathlib.Tactic.Linarith

/-!
# Theorems 1–5 (`arXiv:1112.3862v1`)

This module proves Theorems 1, 2, 3, 4, and 5 of Konstantine Zelator, *Five Exponential
Diophantine Equations and Mayhem Problem M429* (`arXiv:1112.3862v1`), characterizing the positive
integer solution sets of the five three-variable exponential Diophantine equations (1)–(5).

## Main declarations

- `theorem1`, `theorem1_pairwiseDisjoint`: complete pairwise-disjoint solution set for Equation (1)
  $x^{(y^z)} = x^{yz}$ (Mayhem Problem M429).
- `theorem2`, `theorem2_pairwiseDisjoint`: complete pairwise-disjoint solution set for Equation (2)
  $x^{(y^z)} = x^{(z^y)}$.
- `theorem3`, `theorem3_pairwiseDisjoint`, `theorem3_erratum_counterexample`: complete
  pairwise-disjoint solution set for Equation (3) $x^{(y^z)} = y^{xz}$ (including the singleton
  $S_6 = \{(2, 2, 2)\}$ derived in the proof at `main.tex` line 371), together with a verified
  counterexample showing $(2, 2, 2) \in \mathrm{eq3Solutions} \setminus (S_1 \cup \dots \cup S_5)$.
- `theorem4`, `theorem4_pairwiseDisjoint`: complete pairwise-disjoint solution set for Equation (4)
  $x^{yz} = y^{xz}$.
- `theorem5_part1`, `theorem5_part2`, `theorem5_part3`: parts (i), (ii), and (iii) for Equation (5)
  $x^{(y^z)} = z^{xy}$.

## Source correspondence

- Compiled TeX source: `main.tex` (`arXiv:1112.3862v1`):
  - Theorem 1 (lines 74–89): `theorem1`, `theorem1_pairwiseDisjoint`.
  - Theorem 2 (lines 128–155, proof lines 311–348): `theorem2`, `theorem2_pairwiseDisjoint`.
  - Theorem 3 (lines 159–182, proof lines 349–376): `theorem3`, `theorem3_pairwiseDisjoint`,
    `theorem3_erratum_counterexample`.
  - Theorem 4 (lines 184–220, proof lines 378–422): `theorem4`, `theorem4_pairwiseDisjoint`.
  - Theorem 5 (lines 224–248, proof lines 441–490): `theorem5_part1`, `theorem5_part2`,
    `theorem5_part3`.

## Formalization notes

- In Theorem 3 (`main.tex` lines 166–181), the singleton set $S_6 = \{(2, 2, 2)\}$ is omitted from
  the union $S_1 \cup \dots \cup S_5$ even though $a = 2 = b = c$ is explicitly obtained in the
  proof (`main.tex` line 371). `theorem3` includes `eq3S6 = {(2, 2, 2)}`, and
  `theorem3_erratum_counterexample` proves that $(2, 2, 2)$ solves Equation (3) but does not lie
  in `eq3S1 ∪ eq3S2 ∪ eq3S3 ∪ eq3S4 ∪ eq3S5`.
-/

public section

namespace Papers.arxiv_1112_3862

/-! ### Helper Lemmas on Positive-Integer Powers -/

/-- Helper for Equation (1) over positive natural numbers:
for `0 < y` and `0 < z`, `y ^ z = y * z` holds if and only if `z = 1` or `(y = 2 ∧ z = 2)`. -/
private lemma nat_pow_eq_mul_iff {y z : ℕ} (hy : 0 < y) (hz : 0 < z) :
    y ^ z = y * z ↔ z = 1 ∨ (y = 2 ∧ z = 2) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hz) with rfl | hz2
    · exact Or.inl rfl
    · right
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hy) with rfl | hy2
      · simp at h
        omega
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hz2) with rfl | hz3
        · have hy_eq : y = 2 := by nlinarith
          exact ⟨hy_eq, rfl⟩
        · exfalso
          have hgt : z < 2 ^ (z - 1) := lemma1_part2 (n := (⟨z, hz⟩ : ℕ+)) hz3
          have hpow_le : 2 ^ (z - 1) ≤ y ^ (z - 1) := Nat.pow_le_pow_left hy2 (z - 1)
          have hsplit : y ^ z = y * y ^ (z - 1) := by
            conv_lhs => rw [show z = (z - 1) + 1 by omega, pow_succ']
          nlinarith
  · rintro (rfl | ⟨rfl, rfl⟩)
    · simp
    · rfl

/-- Helper: for natural numbers `2 ≤ b` and `2 ≤ c`, `b ^ c = 4 ↔ b = 2 ∧ c = 2`. -/
private lemma nat_pow_eq_four_iff {b c : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c) :
    b ^ c = 4 ↔ b = 2 ∧ c = 2 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hc_le : c ≤ 2 := by
      by_contra hc3
      have h1 : 2 ^ c ≤ b ^ c := Nat.pow_le_pow_left hb c
      have h2 : 8 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ c)
      omega
    have hc2 : c = 2 := by omega
    rw [hc2] at h
    have hb2 : b = 2 := by nlinarith
    exact ⟨hb2, hc2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-! ### 1. Theorem 1 (Mayhem Problem M429: $x^{(y^z)} = x^{yz}$) -/

/-- **Theorem 1** (`main.tex` lines 74–89):
the solution set $S$ of $x^{(y^z)} = x^{yz}$ over $\mathbb{Z}^+$ is the union
$S_1 \cup S_2 \cup S_3$. -/
theorem theorem1 :
    eq1Solutions = eq1S1 ∪ eq1S2 ∪ eq1S3 := by
  ext ⟨x, y, z⟩
  simp only [mem_eq1Solutions_iff, Set.mem_union, mem_eq1S1_iff, mem_eq1S2_iff, mem_eq1S3_iff,
    Prod.mk.injEq]
  refine ⟨fun h ↦ ?_, ?_⟩
  · simp only [← PNat.coe_inj, PNat.pow_coe, PNat.mul_coe, PNat.val_ofNat] at h ⊢
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt x.pos) with hx1 | hx2
    · exact Or.inl (Or.inl ⟨y, z, hx1.symm, rfl, rfl⟩)
    · have hexp : (y : ℕ) ^ (z : ℕ) = (y : ℕ) * (z : ℕ) := (Nat.pow_right_inj hx2).mp h
      rcases (nat_pow_eq_mul_iff y.pos z.pos).mp hexp with hz1 | ⟨hy2, hz2⟩
      · exact Or.inl (Or.inr ⟨x, y, hx2, rfl, rfl, hz1⟩)
      · exact Or.inr ⟨x, hx2, rfl, hy2, hz2⟩
  · rintro ((⟨b, c, rfl, rfl, rfl⟩ | ⟨a, b, _, rfl, rfl, rfl⟩) | ⟨a, _, rfl, rfl, rfl⟩)
    · simp
    · simp
    · rfl

/-- Pairwise disjointness of $S_1, S_2, S_3$ in Theorem 1 (`main.tex` line 77). -/
theorem theorem1_pairwiseDisjoint :
    Disjoint eq1S1 eq1S2 ∧ Disjoint eq1S1 eq1S3 ∧ Disjoint eq1S2 eq1S3 := by
  simp only [Set.disjoint_left, mem_eq1S1_iff, mem_eq1S2_iff, mem_eq1S3_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y, z⟩ ⟨b, c, h1⟩ ⟨a, d, ha2, h2⟩
    cases h1; cases h2
    exact absurd ha2 (by decide)
  · rintro ⟨x, y, z⟩ ⟨b, c, h1⟩ ⟨a, ha2, h2⟩
    cases h1; cases h2
    exact absurd ha2 (by decide)
  · rintro ⟨x, y, z⟩ ⟨a₁, b₁, _, h1⟩ ⟨a₂, _, h2⟩
    cases h1; cases h2

/-! ### 2. Theorem 2 ($x^{(y^z)} = x^{(z^y)}$) -/

/-- **Theorem 2** (`main.tex` lines 128–155, proof lines 311–348):
the solution set $S$ of $x^{(y^z)} = x^{(z^y)}$ over $\mathbb{Z}^+$ is the union
$S_1 \cup S_2 \cup S_3 \cup S_4 \cup S_5$. -/
theorem theorem2 :
    eq2Solutions = eq2S1 ∪ eq2S2 ∪ eq2S3 ∪ eq2S4 ∪ eq2S5 := by
  ext ⟨x, y, z⟩
  simp only [mem_eq2Solutions_iff, Set.mem_union, mem_eq2S1_iff, mem_eq2S2_iff, mem_eq2S3_iff,
    mem_eq2S4_iff, mem_eq2S5_iff, Prod.mk.injEq]
  refine ⟨fun h ↦ ?_, ?_⟩
  · simp only [← PNat.coe_inj, PNat.pow_coe, PNat.val_ofNat] at h ⊢
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt x.pos) with hx1 | hx2
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨y, z, hx1.symm, rfl, rfl⟩)))
    · have hexp : (y : ℕ) ^ (z : ℕ) = (z : ℕ) ^ (y : ℕ) := (Nat.pow_right_inj hx2).mp h
      rcases (Nat.pow_eq_pow_comm_iff y.pos z.pos).mp hexp with
        hyz | ⟨hy4, hz2⟩ | ⟨hy2, hz4⟩
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt y.pos) with hy1 | hy2
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx2, rfl, hy1.symm, hyz.symm.trans hy1.symm⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨x, y, hx2, hy2, rfl, rfl, hyz.symm⟩))
      · exact Or.inl (Or.inr ⟨x, hx2, rfl, hy4, hz2⟩)
      · exact Or.inr ⟨x, hx2, rfl, hy2, hz4⟩
  · rintro (((((⟨b, c, rfl, rfl, rfl⟩ | ⟨a, _, rfl, rfl, rfl⟩) |
        ⟨a, b, _, _, rfl, rfl, rfl⟩) | ⟨a, _, rfl, rfl, rfl⟩) | ⟨a, _, rfl, rfl, rfl⟩))
    · simp
    · rfl
    · rfl
    · rfl
    · rfl

/-- Pairwise disjointness of $S_1, S_2, S_3, S_4, S_5$ in Theorem 2. -/
theorem theorem2_pairwiseDisjoint :
    Disjoint eq2S1 eq2S2 ∧ Disjoint eq2S1 eq2S3 ∧ Disjoint eq2S1 eq2S4 ∧ Disjoint eq2S1 eq2S5 ∧
    Disjoint eq2S2 eq2S3 ∧ Disjoint eq2S2 eq2S4 ∧ Disjoint eq2S2 eq2S5 ∧
    Disjoint eq2S3 eq2S4 ∧ Disjoint eq2S3 eq2S5 ∧ Disjoint eq2S4 eq2S5 := by
  simp only [Set.disjoint_left, mem_eq2S1_iff, mem_eq2S2_iff, mem_eq2S3_iff, mem_eq2S4_iff,
    mem_eq2S5_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y, z⟩ ⟨b, c, h1⟩ ⟨a, ha2, h2⟩; cases h1; cases h2; exact absurd ha2 (by decide)
  · rintro ⟨x, y, z⟩ ⟨b, c, h1⟩ ⟨a, d, ha2, _, h2⟩
    cases h1; cases h2; exact absurd ha2 (by decide)
  · rintro ⟨x, y, z⟩ ⟨b, c, h1⟩ ⟨a, ha2, h2⟩; cases h1; cases h2; exact absurd ha2 (by decide)
  · rintro ⟨x, y, z⟩ ⟨b, c, h1⟩ ⟨a, ha2, h2⟩; cases h1; cases h2; exact absurd ha2 (by decide)
  · rintro ⟨x, y, z⟩ ⟨a₁, _, h1⟩ ⟨a₂, b₂, _, hb2, h2⟩
    cases h1; cases h2; exact absurd hb2 (by decide)
  · rintro ⟨x, y, z⟩ ⟨a₁, _, h1⟩ ⟨a₂, _, h2⟩; cases h1; cases h2
  · rintro ⟨x, y, z⟩ ⟨a₁, _, h1⟩ ⟨a₂, _, h2⟩; cases h1; cases h2
  · rintro ⟨x, y, z⟩ ⟨a₁, b₁, _, _, h1⟩ ⟨a₂, _, h2⟩; cases h1; cases h2
  · rintro ⟨x, y, z⟩ ⟨a₁, b₁, _, _, h1⟩ ⟨a₂, _, h2⟩; cases h1; cases h2
  · rintro ⟨x, y, z⟩ ⟨a₁, _, h1⟩ ⟨a₂, _, h2⟩; cases h1; cases h2

/-! ### 3. Theorem 3 ($x^{(y^z)} = y^{xz}$) -/

/-- **Theorem 3 (repaired union including $S_6 = \{(2, 2, 2)\}$)** (`main.tex` lines 159–182,
proof lines 349–376):
the solution set $S$ of $x^{(y^z)} = y^{xz}$ over $\mathbb{Z}^+$ is the union
$S_1 \cup S_2 \cup S_3 \cup S_4 \cup S_5 \cup S_6$, where $S_6 = \{(2, 2, 2)\}$. -/
theorem theorem3 :
    eq3Solutions = eq3S1 ∪ eq3S2 ∪ eq3S3 ∪ eq3S4 ∪ eq3S5 ∪ eq3S6 := by
  ext ⟨x, y, z⟩
  simp only [mem_eq3Solutions_iff, Set.mem_union, mem_eq3S1_iff, mem_eq3S2_iff, mem_eq3S3_iff,
    mem_eq3S4_iff, mem_eq3S5_iff, mem_eq3S6_iff, Prod.mk.injEq]
  refine ⟨fun h ↦ ?_, ?_⟩
  · simp only [← PNat.coe_inj, PNat.pow_coe, PNat.mul_coe, PNat.val_ofNat] at h ⊢
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt x.pos) with hx1 | hx2
    · have hx1' : (x : ℕ) = 1 := hx1.symm
      rw [hx1', one_pow, one_mul] at h
      have hy1 : (y : ℕ) = 1 := (Nat.pow_eq_one.mp h.symm).resolve_right z.ne_zero
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨z, hx1', hy1, rfl⟩))))
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt y.pos) with hy1 | hy2
      · have hy1' : (y : ℕ) = 1 := hy1.symm
        rw [hy1', one_pow, pow_one, one_pow] at h
        omega
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt z.pos) with hz1 | hz2
        · have hz1' : (z : ℕ) = 1 := hz1.symm
          rw [hz1', pow_one, mul_one] at h
          rcases (Nat.pow_eq_pow_comm_iff x.pos y.pos).mp h with
            hxy | ⟨hx4, hy2'⟩ | ⟨hx2', hy4⟩
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx2, rfl, hxy.symm, hz1'⟩))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hx4, hy2', hz1'⟩)))
          · exact Or.inl (Or.inl (Or.inr ⟨hx2', hy4, hz1'⟩))
        · have hrhs : (y : ℕ) ^ ((x : ℕ) * (z : ℕ)) = ((y : ℕ) ^ (z : ℕ)) ^ (x : ℕ) := by
            rw [← pow_mul, mul_comm]
          rw [hrhs] at h
          have hyz_pos : 0 < (y : ℕ) ^ (z : ℕ) := pow_pos y.pos _
          rcases (Nat.pow_eq_pow_comm_iff x.pos hyz_pos).mp h with
            hxyz | ⟨_, hyz2⟩ | ⟨hx_eq2, hyz4⟩
          · exact Or.inl (Or.inr ⟨y, z, hy2, hz2, hxyz, rfl, rfl⟩)
          · exfalso
            have h1 : 2 ^ (z : ℕ) ≤ (y : ℕ) ^ (z : ℕ) := Nat.pow_le_pow_left hy2 _
            have h2 : 4 ≤ 2 ^ (z : ℕ) :=
              Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ (z : ℕ))
            omega
          · obtain ⟨hy_eq2, hz_eq2⟩ := (nat_pow_eq_four_iff hy2 hz2).mp hyz4
            exact Or.inr ⟨hx_eq2, hy_eq2, hz_eq2⟩
  · rintro ((((((⟨c, rfl, rfl, rfl⟩ | ⟨a, _, rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl⟩) |
        ⟨rfl, rfl, rfl⟩) | ⟨b, c, _, _, rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl⟩))
    · simp
    · simp
    · rfl
    · rfl
    · rw [← PNat.coe_inj, PNat.pow_coe, PNat.pow_coe, PNat.pow_coe, PNat.mul_coe, ← pow_mul,
        mul_comm]
      congr 2
    · rfl

/-- **Erratum witness for Theorem 3** (`main.tex` lines 166–181 vs. line 371):
the triple $(2, 2, 2)$ is a positive integer solution to $x^{(y^z)} = y^{xz}$, yet does not belong
to the unamended five-part union $S_1 \cup S_2 \cup S_3 \cup S_4 \cup S_5$. -/
theorem theorem3_erratum_counterexample :
    ((2, 2, 2) : ℕ+ × ℕ+ × ℕ+) ∈ eq3Solutions ∧
      ((2, 2, 2) : ℕ+ × ℕ+ × ℕ+) ∉ eq3S1 ∪ eq3S2 ∪ eq3S3 ∪ eq3S4 ∪ eq3S5 := by
  refine ⟨mem_eq3Solutions_iff.mpr rfl, ?_⟩
  simp only [Set.mem_union, mem_eq3S1_iff, mem_eq3S2_iff, mem_eq3S3_iff, mem_eq3S4_iff,
    mem_eq3S5_iff, Prod.mk.injEq]
  rintro ((((⟨c, h1, _, _⟩ | ⟨a, _, _, _, h3⟩) | ⟨h1, _, _⟩) | ⟨_, h2, _⟩) |
    ⟨b, c, _, _, h1, rfl, rfl⟩)
  · exact absurd h1 (by decide)
  · exact absurd h3 (by decide)
  · exact absurd h1 (by decide)
  · exact absurd h2 (by decide)
  · exact absurd h1 (by decide)

/-- Pairwise disjointness of $S_1, S_2, S_3, S_4, S_5, S_6$ in Theorem 3. -/
theorem theorem3_pairwiseDisjoint :
    Disjoint eq3S1 eq3S2 ∧ Disjoint eq3S1 eq3S3 ∧ Disjoint eq3S1 eq3S4 ∧
    Disjoint eq3S1 eq3S5 ∧ Disjoint eq3S1 eq3S6 ∧
    Disjoint eq3S2 eq3S3 ∧ Disjoint eq3S2 eq3S4 ∧ Disjoint eq3S2 eq3S5 ∧ Disjoint eq3S2 eq3S6 ∧
    Disjoint eq3S3 eq3S4 ∧ Disjoint eq3S3 eq3S5 ∧ Disjoint eq3S3 eq3S6 ∧
    Disjoint eq3S4 eq3S5 ∧ Disjoint eq3S4 eq3S6 ∧ Disjoint eq3S5 eq3S6 := by
  simp only [Set.disjoint_left, mem_eq3S1_iff, mem_eq3S2_iff, mem_eq3S3_iff, mem_eq3S4_iff,
    mem_eq3S5_iff, mem_eq3S6_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y, z⟩ ⟨c, h1⟩ ⟨a, ha2, h2⟩; cases h1; cases h2; exact absurd ha2 (by decide)
  · rintro ⟨x, y, z⟩ ⟨c, h1⟩ h2; cases h1; cases h2
  · rintro ⟨x, y, z⟩ ⟨c, h1⟩ h2; cases h1; cases h2
  · rintro ⟨x, y, z⟩ ⟨c, h1⟩ ⟨b, d, hb2, _, h2⟩
    rcases Prod.mk.inj h1 with ⟨hx1, h1'⟩
    rcases Prod.mk.inj h1' with ⟨hy1, _⟩
    rcases Prod.mk.inj h2 with ⟨_, h2'⟩
    rcases Prod.mk.inj h2' with ⟨hyb, _⟩
    rw [hy1] at hyb
    rw [← hyb] at hb2
    exact absurd hb2 (by decide)
  · rintro ⟨x, y, z⟩ ⟨c, h1⟩ h2; cases h1; cases h2
  · rintro ⟨x, y, z⟩ ⟨a, _, h1⟩ h2; cases h1; cases h2
  · rintro ⟨x, y, z⟩ ⟨a, _, h1⟩ h2; cases h1; cases h2
  · rintro ⟨x, y, z⟩ ⟨a, _, h1⟩ ⟨b, c, _, hc2, h2⟩
    rcases Prod.mk.inj h1 with ⟨_, h1'⟩
    rcases Prod.mk.inj h1' with ⟨_, rfl⟩
    rcases Prod.mk.inj h2 with ⟨_, h2'⟩
    rcases Prod.mk.inj h2' with ⟨_, h3⟩
    subst h3
    exact absurd hc2 (by decide)
  · rintro ⟨x, y, z⟩ ⟨a, _, h1⟩ h2; cases h1; cases h2
  · rintro ⟨x, y, z⟩ h1 h2; cases h1; cases h2
  · rintro ⟨x, y, z⟩ h1 ⟨b, c, _, hc2, h2⟩
    rcases Prod.mk.inj h1 with ⟨_, h1'⟩
    rcases Prod.mk.inj h1' with ⟨_, rfl⟩
    rcases Prod.mk.inj h2 with ⟨_, h2'⟩
    rcases Prod.mk.inj h2' with ⟨_, h3⟩
    subst h3
    exact absurd hc2 (by decide)
  · rintro ⟨x, y, z⟩ h1 h2; cases h1; cases h2
  · rintro ⟨x, y, z⟩ h1 ⟨b, c, _, hc2, h2⟩
    rcases Prod.mk.inj h1 with ⟨_, h1'⟩
    rcases Prod.mk.inj h1' with ⟨_, rfl⟩
    rcases Prod.mk.inj h2 with ⟨_, h2'⟩
    rcases Prod.mk.inj h2' with ⟨_, h3⟩
    subst h3
    exact absurd hc2 (by decide)
  · rintro ⟨x, y, z⟩ h1 h2; cases h1; cases h2
  · rintro ⟨x, y, z⟩ ⟨b, c, _, _, h1⟩ h2
    rcases Prod.mk.inj h1 with ⟨h1x, h1'⟩
    rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩
    rcases Prod.mk.inj h2 with ⟨h2x, h2'⟩
    rcases Prod.mk.inj h2' with ⟨h2y, h2z⟩
    subst h2y h2z
    rw [h1x] at h2x
    exact absurd h2x (by decide)

/-! ### 4. Theorem 4 ($x^{yz} = y^{xz}$) -/

/-- **Theorem 4** (`main.tex` lines 184–220, proof lines 378–422):
the solution set $S$ of $x^{yz} = y^{xz}$ over $\mathbb{Z}^+$ is the union
$S_1 \cup S_2 \cup S_3 \cup S_4 \cup S_5 \cup S_6 \cup S_7$. -/
theorem theorem4 :
    eq4Solutions = eq4S1 ∪ eq4S2 ∪ eq4S3 ∪ eq4S4 ∪ eq4S5 ∪ eq4S6 ∪ eq4S7 := by
  ext ⟨x, y, z⟩
  simp only [mem_eq4Solutions_iff, Set.mem_union, mem_eq4S1_iff, mem_eq4S2_iff, mem_eq4S3_iff,
    mem_eq4S4_iff, mem_eq4S5_iff, mem_eq4S6_iff, mem_eq4S7_iff, Prod.mk.injEq]
  refine ⟨fun h ↦ ?_, ?_⟩
  · simp only [← PNat.coe_inj, PNat.pow_coe, PNat.mul_coe, PNat.val_ofNat] at h ⊢
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt x.pos) with hx1 | hx2
    · have hx1' : (x : ℕ) = 1 := hx1.symm
      rw [hx1', one_pow, one_mul] at h
      have hy1 : (y : ℕ) = 1 := (Nat.pow_eq_one.mp h.symm).resolve_right z.ne_zero
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨z, hx1', hy1, rfl⟩)))))
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt y.pos) with hy1 | hy2
      · have hy1' : (y : ℕ) = 1 := hy1.symm
        rw [hy1', one_mul, one_pow] at h
        have hx1 : (x : ℕ) = 1 := (Nat.pow_eq_one.mp h).resolve_right z.ne_zero
        omega
      · have hz_rew : ((x : ℕ) ^ (y : ℕ)) ^ (z : ℕ) = ((y : ℕ) ^ (x : ℕ)) ^ (z : ℕ) := by
          rw [← pow_mul, ← pow_mul]
          exact h
        have hxy : (x : ℕ) ^ (y : ℕ) = (y : ℕ) ^ (x : ℕ) :=
          (Nat.pow_left_inj z.ne_zero).mp hz_rew
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt z.pos) with hz1 | hz2
        · have hz1' : (z : ℕ) = 1 := hz1.symm
          rcases (Nat.pow_eq_pow_comm_iff x.pos y.pos).mp hxy with
            hxy' | ⟨hx4, hy2'⟩ | ⟨hx2', hy4⟩
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
              ⟨x, hx2, rfl, hxy'.symm, hz1'⟩)))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hx4, hy2', hz1'⟩))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hx2', hy4, hz1'⟩)))
        · rcases (Nat.pow_eq_pow_comm_iff x.pos y.pos).mp hxy with
            hxy' | ⟨hx4, hy2'⟩ | ⟨hx2', hy4⟩
          · exact Or.inl (Or.inl (Or.inr ⟨x, z, hx2, hz2, rfl, hxy'.symm, rfl⟩))
          · exact Or.inl (Or.inr ⟨z, hz2, hx4, hy2', rfl⟩)
          · exact Or.inr ⟨z, hz2, hx2', hy4, rfl⟩
  · rintro ((((((⟨c, rfl, rfl, rfl⟩ | ⟨a, _, rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl⟩) |
        ⟨rfl, rfl, rfl⟩) | ⟨a, c, _, _, rfl, rfl, rfl⟩) | ⟨c, _, rfl, rfl, rfl⟩) |
        ⟨c, _, rfl, rfl, rfl⟩)
    · simp
    · rfl
    · rfl
    · rfl
    · rfl
    · rw [PNat.mul_coe, PNat.mul_coe, pow_mul, pow_mul]
      rfl
    · rw [PNat.mul_coe, PNat.mul_coe, pow_mul, pow_mul]
      rfl

/-- Pairwise disjointness of $S_1, S_2, S_3, S_4, S_5, S_6, S_7$ in Theorem 4. -/
theorem theorem4_pairwiseDisjoint :
    Disjoint eq4S1 eq4S2 ∧ Disjoint eq4S1 eq4S3 ∧ Disjoint eq4S1 eq4S4 ∧
    Disjoint eq4S1 eq4S5 ∧ Disjoint eq4S1 eq4S6 ∧ Disjoint eq4S1 eq4S7 ∧
    Disjoint eq4S2 eq4S3 ∧ Disjoint eq4S2 eq4S4 ∧ Disjoint eq4S2 eq4S5 ∧
    Disjoint eq4S2 eq4S6 ∧ Disjoint eq4S2 eq4S7 ∧
    Disjoint eq4S3 eq4S4 ∧ Disjoint eq4S3 eq4S5 ∧ Disjoint eq4S3 eq4S6 ∧ Disjoint eq4S3 eq4S7 ∧
    Disjoint eq4S4 eq4S5 ∧ Disjoint eq4S4 eq4S6 ∧ Disjoint eq4S4 eq4S7 ∧
    Disjoint eq4S5 eq4S6 ∧ Disjoint eq4S5 eq4S7 ∧ Disjoint eq4S6 eq4S7 := by
  simp only [Set.disjoint_left, mem_eq4S1_iff, mem_eq4S2_iff, mem_eq4S3_iff, mem_eq4S4_iff,
    mem_eq4S5_iff, mem_eq4S6_iff, mem_eq4S7_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y, z⟩ ⟨c, h1⟩ ⟨a, ha2, h2⟩; cases h1; cases h2; exact absurd ha2 (by decide)
  · rintro ⟨x, y, z⟩ ⟨c, h1⟩ h2; cases h1; cases h2
  · rintro ⟨x, y, z⟩ ⟨c, h1⟩ h2; cases h1; cases h2
  · rintro ⟨x, y, z⟩ ⟨c, h1⟩ ⟨a, d, ha2, _, h2⟩; cases h1; cases h2; exact absurd ha2 (by decide)
  · rintro ⟨x, y, z⟩ ⟨c, h1⟩ ⟨d, _, h2⟩; cases h1; cases h2
  · rintro ⟨x, y, z⟩ ⟨c, h1⟩ ⟨d, _, h2⟩; cases h1; cases h2
  · rintro ⟨x, y, z⟩ ⟨a, _, h1⟩ h2; cases h1; cases h2
  · rintro ⟨x, y, z⟩ ⟨a, _, h1⟩ h2; cases h1; cases h2
  · rintro ⟨x, y, z⟩ ⟨a₁, _, h1⟩ ⟨a₂, c₂, _, hc2, h2⟩
    cases h1; cases h2; exact absurd hc2 (by decide)
  · rintro ⟨x, y, z⟩ ⟨a₁, _, h1⟩ ⟨c₂, hc2, h2⟩; cases h1; cases h2
  · rintro ⟨x, y, z⟩ ⟨a₁, _, h1⟩ ⟨c₂, hc2, h2⟩; cases h1; cases h2
  · rintro ⟨x, y, z⟩ h1 h2; cases h1; cases h2
  · rintro ⟨x, y, z⟩ h1 ⟨a, c, _, hc2, h2⟩; cases h1; cases h2
  · rintro ⟨x, y, z⟩ h1 ⟨c, hc2, h2⟩; cases h1; cases h2; exact absurd hc2 (by decide)
  · rintro ⟨x, y, z⟩ h1 ⟨c, hc2, h2⟩; cases h1; cases h2
  · rintro ⟨x, y, z⟩ h1 ⟨a, c, _, hc2, h2⟩; cases h1; cases h2
  · rintro ⟨x, y, z⟩ h1 ⟨c, hc2, h2⟩; cases h1; cases h2
  · rintro ⟨x, y, z⟩ h1 ⟨c, hc2, h2⟩; cases h1; cases h2; exact absurd hc2 (by decide)
  · rintro ⟨x, y, z⟩ ⟨a, c₁, _, _, h1⟩ ⟨c₂, _, h2⟩; cases h1; cases h2
  · rintro ⟨x, y, z⟩ ⟨a, c₁, _, _, h1⟩ ⟨c₂, _, h2⟩; cases h1; cases h2
  · rintro ⟨x, y, z⟩ ⟨c₁, _, h1⟩ ⟨c₂, _, h2⟩; cases h1; cases h2

/-! ### 5. Theorem 5 ($x^{(y^z)} = z^{xy}$) -/

/-- **Theorem 5(i)** (`main.tex` lines 231–236, proof lines 444–459):
the set $S$ of solutions $(x, y, z) \in (\mathbb{Z}^+)^3$ to $x^{(y^z)} = z^{xy}$ having at least
one coordinate equal to $1$ is $\{(1, b, 1) \mid b \in \mathbb{Z}^+\}$. -/
theorem theorem5_part1 :
    eq5UnitSolutions = {t : ℕ+ × ℕ+ × ℕ+ | ∃ b : ℕ+, t = (1, b, 1)} := by
  ext ⟨x, y, z⟩
  simp only [mem_eq5UnitSolutions_iff, mem_eq5Solutions_iff, Set.mem_ofPred_eq, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · simp only [← PNat.coe_inj, PNat.pow_coe, PNat.mul_coe, PNat.one_coe]
    rintro ⟨heq, hx1 | hy1 | hz1⟩
    · rw [hx1, one_pow, one_mul] at heq
      have hz1 : (z : ℕ) = 1 := (Nat.pow_eq_one.mp heq.symm).resolve_right y.ne_zero
      exact ⟨y, hx1, rfl, hz1⟩
    · rw [hy1, one_pow, mul_one] at heq
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt x.pos) with hx1 | hx2
      · have hx1' : (x : ℕ) = 1 := hx1.symm
        rw [hx1', pow_one, pow_one] at heq
        exact ⟨1, hx1', hy1, heq.symm⟩
      · exfalso
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt z.pos) with hz1 | hz2
        · have hz1' : (z : ℕ) = 1 := hz1.symm
          rw [hz1', one_pow, pow_one] at heq
          omega
        · have hgt : (x : ℕ) < (z : ℕ) ^ (x : ℕ) := by
            have := lemma1_part3 (c := z) (n := x) hz2
            simpa only [← PNat.coe_lt_coe, PNat.pow_coe] using this
          rw [pow_one] at heq
          omega
    · rw [hz1, pow_one, one_pow] at heq
      have hx1 : (x : ℕ) = 1 := (Nat.pow_eq_one.mp heq).resolve_right y.ne_zero
      exact ⟨y, hx1, rfl, hz1⟩
  · rintro ⟨b, rfl, rfl, rfl⟩
    refine ⟨?_, Or.inl rfl⟩
    simp

/-- **Theorem 5(ii)** (`main.tex` lines 238–239, proof lines 461–468):
the only solution $(x, y, z) \in (\mathbb{Z}^+)^3$ to $x^{(y^z)} = z^{xy}$ with $x \ge 2$,
$y \ge 2$, $z \ge 2$, and $x = z$ is $(2, 2, 2)$. -/
theorem theorem5_part2 {x y z : ℕ+} (hx : 2 ≤ x) (hy : 2 ≤ y) (_hz : 2 ≤ z) (hxz : x = z) :
    (x, y, z) ∈ eq5Solutions ↔ (x, y, z) = (2, 2, 2) := by
  subst hxz
  simp only [mem_eq5Solutions_iff, Prod.mk.injEq]
  refine ⟨fun h ↦ ?_, ?_⟩
  · simp only [← PNat.coe_inj, PNat.pow_coe, PNat.mul_coe, PNat.val_ofNat] at h ⊢
    have hxN : 2 ≤ (x : ℕ) := hx
    have hyN : 2 ≤ (y : ℕ) := hy
    have hexp : (y : ℕ) ^ (x : ℕ) = (x : ℕ) * (y : ℕ) := (Nat.pow_right_inj hxN).mp h
    have hsplit : (y : ℕ) ^ (x : ℕ) = (y : ℕ) * (y : ℕ) ^ ((x : ℕ) - 1) := by
      conv_lhs => rw [show (x : ℕ) = ((x : ℕ) - 1) + 1 by omega, pow_succ']
    have hred : (y : ℕ) ^ ((x : ℕ) - 1) = (x : ℕ) := by
      have hy_pos : 0 < (y : ℕ) := y.pos
      nlinarith
    have hy2 : (y : ℕ) = 2 := by
      by_contra hy_ne
      have hy3 : 3 ≤ y := by
        change 3 ≤ (y : ℕ)
        omega
      have hgt : (x : ℕ) < (y : ℕ) ^ ((x : ℕ) - 1) := by
        have := lemma1_part1 hy3 hx
        simpa only [← PNat.coe_lt_coe, PNat.pow_coe] using this
      omega
    have hx2 : (x : ℕ) = 2 := by
      by_contra hx_ne
      have hx3 : 3 ≤ x := by
        change 3 ≤ (x : ℕ)
        omega
      have hgt : (x : ℕ) < 2 ^ ((x : ℕ) - 1) := by
        have := lemma1_part2 hx3
        simpa only [← PNat.coe_lt_coe, PNat.pow_coe, PNat.val_ofNat] using this
      rw [hy2] at hred
      omega
    exact ⟨hx2, hy2, hx2⟩
  · rintro ⟨rfl, rfl, _⟩
    rfl

/-- **Theorem 5(iii)** (`main.tex` lines 241–246, proof lines 470–488):
the family $F$ of solutions $(x, y, z) \in (\mathbb{Z}^+)^3$ to $x^{(y^z)} = z^{xy}$ with
$x \ge 2$, $y \ge 2$, $z \ge 2$, and $y = z \ne x$ is
$\{(b^b, b, b) \mid b \ge 2,\, b \in \mathbb{Z}^+\}$. -/
theorem theorem5_part3 :
    eq5FamilyF = {t : ℕ+ × ℕ+ × ℕ+ | ∃ b : ℕ+, 2 ≤ b ∧ t = (b ^ (b : ℕ), b, b)} := by
  ext ⟨x, y, z⟩
  simp only [mem_eq5FamilyF_iff, mem_eq5Solutions_iff, Set.mem_ofPred_eq, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · simp only [← PNat.coe_inj, PNat.pow_coe, PNat.mul_coe]
    rintro ⟨heq, _hx2, hy2, _hz2, hyz, hyx⟩
    have hyz_pnat : y = z := PNat.coe_inj.mp hyz
    subst hyz_pnat
    have hrhs : (y : ℕ) ^ ((x : ℕ) * (y : ℕ)) = ((y : ℕ) ^ (y : ℕ)) ^ (x : ℕ) := by
      rw [← pow_mul, mul_comm]
    rw [hrhs] at heq
    have hyy_pos : 0 < (y : ℕ) ^ (y : ℕ) := pow_pos y.pos _
    rcases (Nat.pow_eq_pow_comm_iff x.pos hyy_pos).mp heq with
      hxyy | ⟨_, hyy2⟩ | ⟨hx_eq2, hyy4⟩
    · exact ⟨y, hy2, hxyy, rfl, rfl⟩
    · exfalso
      have hy2N : 2 ≤ (y : ℕ) := hy2
      have h1 : 2 ^ (y : ℕ) ≤ (y : ℕ) ^ (y : ℕ) := Nat.pow_le_pow_left hy2N _
      have h2 : 4 ≤ 2 ^ (y : ℕ) := Nat.pow_le_pow_right (by decide : 0 < 2) hy2N
      omega
    · exfalso
      obtain ⟨hy_eq2, _⟩ := (nat_pow_eq_four_iff hy2 hy2).mp hyy4
      exact absurd (PNat.coe_inj.mp (hy_eq2.trans hx_eq2.symm)) hyx
  · rintro ⟨b, hb2, hx_eq, hy_eq, hz_eq⟩
    rw [hx_eq, hy_eq, hz_eq]
    have hgt : b < b ^ (b : ℕ) := lemma1_part3 (c := b) (n := b) hb2
    refine ⟨?_, le_trans hb2 hgt.le, hb2, hb2, rfl, hgt.ne⟩
    rw [← PNat.coe_inj, PNat.pow_coe, PNat.pow_coe, PNat.pow_coe, PNat.mul_coe, ← pow_mul,
      mul_comm]
    congr 2

end Papers.arxiv_1112_3862
