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

public import PaperLib.NumberTheory.Diophantine.CommutativePower

import Mathlib.Tactic.Linarith

/-!
# Definitions, Solution Families, Result 1, Result 2, and Lemma 1 (`arXiv:1112.3862v1`)

This module formalizes the five three-variable exponential Diophantine equations over $\mathbb{Z}^+$
(`ℕ+`), their candidate solution families $S_i$ and $F$, the key two-variable results over
$\mathbb{Q}^+$ and $\mathbb{Z}^+$ (Results 1 and 2), and the exponential growth inequalities of
Lemma 1 from Konstantine Zelator, *Five Exponential Diophantine Equations and Mayhem Problem
M429* (`arXiv:1112.3862v1`).

## Main declarations

- `eq1Solutions`, `eq2Solutions`, `eq3Solutions`, `eq4Solutions`, `eq5Solutions`: solution sets
  in `ℕ+ × ℕ+ × ℕ+` of Equations (1)–(5), with `@[simp]` membership characterizations.
- `eq1S1`–`eq1S3`, `eq2S1`–`eq2S5`, `eq3S1`–`eq3S6`, `eq4S1`–`eq4S7`, `eq5UnitSolutions`,
  `eq5FamilyF`: candidate solution families for Theorems 1–5, with `@[simp]` membership API.
- `result1_sierpinski_rat`, `result2_pnat`, `result2_pow_iff`: positive rational and positive
  integer classifications for $x^y = y^x$ (Results 1 and 2).
- `lemma1_part1`, `lemma1_part2`, `lemma1_part3`: inductive power-growth bounds (Lemma 1).

## Source correspondence

- Compiled TeX source: `main.tex` (`arXiv:1112.3862v1`):
  - Equation `\label{E1}` (line 68) & Theorem 1 sets $S_1, S_2, S_3$ (lines 74–89):
    `eq1Solutions`, `eq1S1`, `eq1S2`, `eq1S3`.
  - Equation `\label{E2}` (line 97) & Theorem 2 sets $S_1, \dots, S_5$ (lines 128–155):
    `eq2Solutions`, `eq2S1`, `eq2S2`, `eq2S3`, `eq2S4`, `eq2S5`.
  - Equation `\label{E3}` (line 101) & Theorem 3 sets $S_1, \dots, S_5$ and omitted singleton
    $S_6 = \{(2, 2, 2)\}$ (lines 159–182, 371): `eq3Solutions`, `eq3S1`, `eq3S2`, `eq3S3`, `eq3S4`,
    `eq3S5`, `eq3S6`.
  - Equation `\label{E4}` (line 105) & Theorem 4 sets $S_1, \dots, S_7$ (lines 184–220):
    `eq4Solutions`, `eq4S1`, `eq4S2`, `eq4S3`, `eq4S4`, `eq4S5`, `eq4S6`, `eq4S7`.
  - Equation `\label{E5}` (line 111) & Theorem 5 sets $S$ and $F$ (lines 224–248):
    `eq5Solutions`, `eq5UnitSolutions`, `eq5FamilyF`.
  - Result 1 (lines 258–269): `result1_sierpinski_rat`.
  - Result 2 (lines 287–305): `result2_pnat`, `result2_pow_iff`.
  - Lemma 1 (lines 428–439): `lemma1_part1`, `lemma1_part2`, `lemma1_part3`.

## Formalization notes

- In Theorem 3 (`main.tex` lines 166–181), the singleton set $\{(2, 2, 2)\}$ (explicitly derived
  in the proof at line 371) is omitted from the union $S_1 \cup \dots \cup S_5$; we define
  `eq3S6 = {(2, 2, 2)}` to include it.
- In Theorem 4 (`main.tex` lines 194 and 216), `S_t` is a typographical misprint for `S_5` and
  `c \geq ,` is a typographical misprint for `c \geq 2` (consistent with line 400 in the proof).
-/

public section

namespace Papers.arxiv_1112_3862

/-! ### 1. Solution Sets of Equations (1)–(5) over $\mathbb{Z}^+$ (`ℕ+`) -/

/-- Solution set in $\mathbb{Z}^+ \times \mathbb{Z}^+ \times \mathbb{Z}^+$ of Equation (1):
$x^{(y^z)} = x^{yz}$. -/
def eq1Solutions : Set (ℕ+ × ℕ+ × ℕ+) :=
  {t | t.1 ^ (t.2.1 ^ (t.2.2 : ℕ) : ℕ) = t.1 ^ ((t.2.1 * t.2.2 : ℕ+) : ℕ)}

@[simp, grind =]
theorem mem_eq1Solutions_iff {x y z : ℕ+} :
    (x, y, z) ∈ eq1Solutions ↔ x ^ (y ^ (z : ℕ) : ℕ) = x ^ ((y * z : ℕ+) : ℕ) :=
  Iff.rfl

/-- Solution set in $\mathbb{Z}^+ \times \mathbb{Z}^+ \times \mathbb{Z}^+$ of Equation (2):
$x^{(y^z)} = x^{(z^y)}$. -/
def eq2Solutions : Set (ℕ+ × ℕ+ × ℕ+) :=
  {t | t.1 ^ (t.2.1 ^ (t.2.2 : ℕ) : ℕ) = t.1 ^ (t.2.2 ^ (t.2.1 : ℕ) : ℕ)}

@[simp, grind =]
theorem mem_eq2Solutions_iff {x y z : ℕ+} :
    (x, y, z) ∈ eq2Solutions ↔ x ^ (y ^ (z : ℕ) : ℕ) = x ^ (z ^ (y : ℕ) : ℕ) :=
  Iff.rfl

/-- Solution set in $\mathbb{Z}^+ \times \mathbb{Z}^+ \times \mathbb{Z}^+$ of Equation (3):
$x^{(y^z)} = y^{xz}$. -/
def eq3Solutions : Set (ℕ+ × ℕ+ × ℕ+) :=
  {t | t.1 ^ (t.2.1 ^ (t.2.2 : ℕ) : ℕ) = t.2.1 ^ ((t.1 * t.2.2 : ℕ+) : ℕ)}

@[simp, grind =]
theorem mem_eq3Solutions_iff {x y z : ℕ+} :
    (x, y, z) ∈ eq3Solutions ↔ x ^ (y ^ (z : ℕ) : ℕ) = y ^ ((x * z : ℕ+) : ℕ) :=
  Iff.rfl

/-- Solution set in $\mathbb{Z}^+ \times \mathbb{Z}^+ \times \mathbb{Z}^+$ of Equation (4):
$x^{yz} = y^{xz}$. -/
def eq4Solutions : Set (ℕ+ × ℕ+ × ℕ+) :=
  {t | t.1 ^ ((t.2.1 * t.2.2 : ℕ+) : ℕ) = t.2.1 ^ ((t.1 * t.2.2 : ℕ+) : ℕ)}

@[simp, grind =]
theorem mem_eq4Solutions_iff {x y z : ℕ+} :
    (x, y, z) ∈ eq4Solutions ↔ x ^ ((y * z : ℕ+) : ℕ) = y ^ ((x * z : ℕ+) : ℕ) :=
  Iff.rfl

/-- Solution set in $\mathbb{Z}^+ \times \mathbb{Z}^+ \times \mathbb{Z}^+$ of Equation (5):
$x^{(y^z)} = z^{xy}$. -/
def eq5Solutions : Set (ℕ+ × ℕ+ × ℕ+) :=
  {t | t.1 ^ (t.2.1 ^ (t.2.2 : ℕ) : ℕ) = t.2.2 ^ ((t.1 * t.2.1 : ℕ+) : ℕ)}

@[simp, grind =]
theorem mem_eq5Solutions_iff {x y z : ℕ+} :
    (x, y, z) ∈ eq5Solutions ↔ x ^ (y ^ (z : ℕ) : ℕ) = z ^ ((x * y : ℕ+) : ℕ) :=
  Iff.rfl

/-! ### 2. Candidate Solution Families for Theorems 1–5 -/

/-- Family $S_1 = \{(1, b, c) \mid b, c \in \mathbb{Z}^+\}$ in Theorem 1. -/
def eq1S1 : Set (ℕ+ × ℕ+ × ℕ+) :=
  {t | ∃ b c : ℕ+, t = (1, b, c)}

@[simp, grind =]
theorem mem_eq1S1_iff {t : ℕ+ × ℕ+ × ℕ+} :
    t ∈ eq1S1 ↔ ∃ b c : ℕ+, t = (1, b, c) :=
  Iff.rfl

/-- Family $S_2 = \{(a, b, 1) \mid a \ge 2,\, a, b \in \mathbb{Z}^+\}$ in Theorem 1. -/
def eq1S2 : Set (ℕ+ × ℕ+ × ℕ+) :=
  {t | ∃ a b : ℕ+, 2 ≤ a ∧ t = (a, b, 1)}

@[simp, grind =]
theorem mem_eq1S2_iff {t : ℕ+ × ℕ+ × ℕ+} :
    t ∈ eq1S2 ↔ ∃ a b : ℕ+, 2 ≤ a ∧ t = (a, b, 1) :=
  Iff.rfl

/-- Family $S_3 = \{(a, 2, 2) \mid a \ge 2,\, a \in \mathbb{Z}^+\}$ in Theorem 1. -/
def eq1S3 : Set (ℕ+ × ℕ+ × ℕ+) :=
  {t | ∃ a : ℕ+, 2 ≤ a ∧ t = (a, 2, 2)}

@[simp, grind =]
theorem mem_eq1S3_iff {t : ℕ+ × ℕ+ × ℕ+} :
    t ∈ eq1S3 ↔ ∃ a : ℕ+, 2 ≤ a ∧ t = (a, 2, 2) :=
  Iff.rfl

/-- Family $S_1 = \{(1, b, c) \mid b, c \in \mathbb{Z}^+\}$ in Theorem 2. -/
def eq2S1 : Set (ℕ+ × ℕ+ × ℕ+) :=
  {t | ∃ b c : ℕ+, t = (1, b, c)}

@[simp, grind =]
theorem mem_eq2S1_iff {t : ℕ+ × ℕ+ × ℕ+} :
    t ∈ eq2S1 ↔ ∃ b c : ℕ+, t = (1, b, c) :=
  Iff.rfl

/-- Family $S_2 = \{(a, 1, 1) \mid a \ge 2,\, a \in \mathbb{Z}^+\}$ in Theorem 2. -/
def eq2S2 : Set (ℕ+ × ℕ+ × ℕ+) :=
  {t | ∃ a : ℕ+, 2 ≤ a ∧ t = (a, 1, 1)}

@[simp, grind =]
theorem mem_eq2S2_iff {t : ℕ+ × ℕ+ × ℕ+} :
    t ∈ eq2S2 ↔ ∃ a : ℕ+, 2 ≤ a ∧ t = (a, 1, 1) :=
  Iff.rfl

/-- Family $S_3 = \{(a, b, b) \mid a \ge 2,\, b \ge 2,\, a, b \in \mathbb{Z}^+\}$ in Theorem 2.
-/
def eq2S3 : Set (ℕ+ × ℕ+ × ℕ+) :=
  {t | ∃ a b : ℕ+, 2 ≤ a ∧ 2 ≤ b ∧ t = (a, b, b)}

@[simp, grind =]
theorem mem_eq2S3_iff {t : ℕ+ × ℕ+ × ℕ+} :
    t ∈ eq2S3 ↔ ∃ a b : ℕ+, 2 ≤ a ∧ 2 ≤ b ∧ t = (a, b, b) :=
  Iff.rfl

/-- Family $S_4 = \{(a, 4, 2) \mid a \ge 2,\, a \in \mathbb{Z}^+\}$ in Theorem 2. -/
def eq2S4 : Set (ℕ+ × ℕ+ × ℕ+) :=
  {t | ∃ a : ℕ+, 2 ≤ a ∧ t = (a, 4, 2)}

@[simp, grind =]
theorem mem_eq2S4_iff {t : ℕ+ × ℕ+ × ℕ+} :
    t ∈ eq2S4 ↔ ∃ a : ℕ+, 2 ≤ a ∧ t = (a, 4, 2) :=
  Iff.rfl

/-- Family $S_5 = \{(a, 2, 4) \mid a \ge 2,\, a \in \mathbb{Z}^+\}$ in Theorem 2. -/
def eq2S5 : Set (ℕ+ × ℕ+ × ℕ+) :=
  {t | ∃ a : ℕ+, 2 ≤ a ∧ t = (a, 2, 4)}

@[simp, grind =]
theorem mem_eq2S5_iff {t : ℕ+ × ℕ+ × ℕ+} :
    t ∈ eq2S5 ↔ ∃ a : ℕ+, 2 ≤ a ∧ t = (a, 2, 4) :=
  Iff.rfl

/-- Family $S_1 = \{(1, 1, c) \mid c \in \mathbb{Z}^+\}$ in Theorem 3. -/
def eq3S1 : Set (ℕ+ × ℕ+ × ℕ+) :=
  {t | ∃ c : ℕ+, t = (1, 1, c)}

@[simp, grind =]
theorem mem_eq3S1_iff {t : ℕ+ × ℕ+ × ℕ+} :
    t ∈ eq3S1 ↔ ∃ c : ℕ+, t = (1, 1, c) :=
  Iff.rfl

/-- Family $S_2 = \{(a, a, 1) \mid a \ge 2,\, a \in \mathbb{Z}^+\}$ in Theorem 3. -/
def eq3S2 : Set (ℕ+ × ℕ+ × ℕ+) :=
  {t | ∃ a : ℕ+, 2 ≤ a ∧ t = (a, a, 1)}

@[simp, grind =]
theorem mem_eq3S2_iff {t : ℕ+ × ℕ+ × ℕ+} :
    t ∈ eq3S2 ↔ ∃ a : ℕ+, 2 ≤ a ∧ t = (a, a, 1) :=
  Iff.rfl

/-- Singleton $S_3 = \{(4, 2, 1)\}$ in Theorem 3. -/
def eq3S3 : Set (ℕ+ × ℕ+ × ℕ+) :=
  {(4, 2, 1)}

@[simp, grind =]
theorem mem_eq3S3_iff {t : ℕ+ × ℕ+ × ℕ+} :
    t ∈ eq3S3 ↔ t = (4, 2, 1) :=
  Iff.rfl

/-- Singleton $S_4 = \{(2, 4, 1)\}$ in Theorem 3. -/
def eq3S4 : Set (ℕ+ × ℕ+ × ℕ+) :=
  {(2, 4, 1)}

@[simp, grind =]
theorem mem_eq3S4_iff {t : ℕ+ × ℕ+ × ℕ+} :
    t ∈ eq3S4 ↔ t = (2, 4, 1) :=
  Iff.rfl

/-- Family $S_5 = \{(b^c, b, c) \mid b \ge 2,\, c \ge 2,\, b, c \in \mathbb{Z}^+\}$ in Theorem 3.
-/
def eq3S5 : Set (ℕ+ × ℕ+ × ℕ+) :=
  {t | ∃ b c : ℕ+, 2 ≤ b ∧ 2 ≤ c ∧ t = (b ^ (c : ℕ), b, c)}

@[simp, grind =]
theorem mem_eq3S5_iff {t : ℕ+ × ℕ+ × ℕ+} :
    t ∈ eq3S5 ↔ ∃ b c : ℕ+, 2 ≤ b ∧ 2 ≤ c ∧ t = (b ^ (c : ℕ), b, c) :=
  Iff.rfl

/-- Singleton $S_6 = \{(2, 2, 2)\}$ for Theorem 3 (derived in the proof of Theorem 3 at
`main.tex` line 371 and omitted from the union statement at lines 166–181). -/
def eq3S6 : Set (ℕ+ × ℕ+ × ℕ+) :=
  {(2, 2, 2)}

@[simp, grind =]
theorem mem_eq3S6_iff {t : ℕ+ × ℕ+ × ℕ+} :
    t ∈ eq3S6 ↔ t = (2, 2, 2) :=
  Iff.rfl

/-- Family $S_1 = \{(1, 1, c) \mid c \in \mathbb{Z}^+\}$ in Theorem 4. -/
def eq4S1 : Set (ℕ+ × ℕ+ × ℕ+) :=
  {t | ∃ c : ℕ+, t = (1, 1, c)}

@[simp, grind =]
theorem mem_eq4S1_iff {t : ℕ+ × ℕ+ × ℕ+} :
    t ∈ eq4S1 ↔ ∃ c : ℕ+, t = (1, 1, c) :=
  Iff.rfl

/-- Family $S_2 = \{(a, a, 1) \mid a \ge 2,\, a \in \mathbb{Z}^+\}$ in Theorem 4. -/
def eq4S2 : Set (ℕ+ × ℕ+ × ℕ+) :=
  {t | ∃ a : ℕ+, 2 ≤ a ∧ t = (a, a, 1)}

@[simp, grind =]
theorem mem_eq4S2_iff {t : ℕ+ × ℕ+ × ℕ+} :
    t ∈ eq4S2 ↔ ∃ a : ℕ+, 2 ≤ a ∧ t = (a, a, 1) :=
  Iff.rfl

/-- Singleton $S_3 = \{(4, 2, 1)\}$ in Theorem 4. -/
def eq4S3 : Set (ℕ+ × ℕ+ × ℕ+) :=
  {(4, 2, 1)}

@[simp, grind =]
theorem mem_eq4S3_iff {t : ℕ+ × ℕ+ × ℕ+} :
    t ∈ eq4S3 ↔ t = (4, 2, 1) :=
  Iff.rfl

/-- Singleton $S_4 = \{(2, 4, 1)\}$ in Theorem 4. -/
def eq4S4 : Set (ℕ+ × ℕ+ × ℕ+) :=
  {(2, 4, 1)}

@[simp, grind =]
theorem mem_eq4S4_iff {t : ℕ+ × ℕ+ × ℕ+} :
    t ∈ eq4S4 ↔ t = (2, 4, 1) :=
  Iff.rfl

/-- Family $S_5 = \{(a, a, c) \mid a \ge 2,\, c \ge 2,\, a, c \in \mathbb{Z}^+\}$ in Theorem 4.
-/
def eq4S5 : Set (ℕ+ × ℕ+ × ℕ+) :=
  {t | ∃ a c : ℕ+, 2 ≤ a ∧ 2 ≤ c ∧ t = (a, a, c)}

@[simp, grind =]
theorem mem_eq4S5_iff {t : ℕ+ × ℕ+ × ℕ+} :
    t ∈ eq4S5 ↔ ∃ a c : ℕ+, 2 ≤ a ∧ 2 ≤ c ∧ t = (a, a, c) :=
  Iff.rfl

/-- Family $S_6 = \{(4, 2, c) \mid c \ge 2,\, c \in \mathbb{Z}^+\}$ in Theorem 4. -/
def eq4S6 : Set (ℕ+ × ℕ+ × ℕ+) :=
  {t | ∃ c : ℕ+, 2 ≤ c ∧ t = (4, 2, c)}

@[simp, grind =]
theorem mem_eq4S6_iff {t : ℕ+ × ℕ+ × ℕ+} :
    t ∈ eq4S6 ↔ ∃ c : ℕ+, 2 ≤ c ∧ t = (4, 2, c) :=
  Iff.rfl

/-- Family $S_7 = \{(2, 4, c) \mid c \ge 2,\, c \in \mathbb{Z}^+\}$ in Theorem 4. -/
def eq4S7 : Set (ℕ+ × ℕ+ × ℕ+) :=
  {t | ∃ c : ℕ+, 2 ≤ c ∧ t = (2, 4, c)}

@[simp, grind =]
theorem mem_eq4S7_iff {t : ℕ+ × ℕ+ × ℕ+} :
    t ∈ eq4S7 ↔ ∃ c : ℕ+, 2 ≤ c ∧ t = (2, 4, c) :=
  Iff.rfl

/-- Set $S$ in Theorem 5(i): solutions $(x, y, z) \in (\mathbb{Z}^+)^3$ to $x^{(y^z)} = z^{xy}$
such that at least one of $x, y, z$ equals $1$. -/
def eq5UnitSolutions : Set (ℕ+ × ℕ+ × ℕ+) :=
  {t ∈ eq5Solutions | t.1 = 1 ∨ t.2.1 = 1 ∨ t.2.2 = 1}

@[simp, grind =]
theorem mem_eq5UnitSolutions_iff {x y z : ℕ+} :
    (x, y, z) ∈ eq5UnitSolutions ↔ (x, y, z) ∈ eq5Solutions ∧ (x = 1 ∨ y = 1 ∨ z = 1) :=
  Iff.rfl

/-- Family $F$ in Theorem 5(iii): solutions $(x, y, z) \in (\mathbb{Z}^+)^3$ to
$x^{(y^z)} = z^{xy}$ such that $x \ge 2$, $y \ge 2$, $z \ge 2$, and $y = z \ne x$. -/
def eq5FamilyF : Set (ℕ+ × ℕ+ × ℕ+) :=
  {t ∈ eq5Solutions | 2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧ 2 ≤ t.2.2 ∧ t.2.1 = t.2.2 ∧ t.2.1 ≠ t.1}

@[simp, grind =]
theorem mem_eq5FamilyF_iff {x y z : ℕ+} :
    (x, y, z) ∈ eq5FamilyF ↔
      (x, y, z) ∈ eq5Solutions ∧ 2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ z ∧ y = z ∧ y ≠ x :=
  Iff.rfl

/-! ### 3. Result 1, Result 2, and Lemma 1 -/

/-- **Result 1** (`main.tex` lines 258–269; Sierpiński 1964, pp. 106–107):
all positive rational solutions $(x, y) \in \mathbb{Q}^+ \times \mathbb{Q}^+$ with $y > x$ to
$x^y = y^x$ are given by $x = (1 + 1/n)^n$ and $y = (1 + 1/n)^{n+1}$ for $n \in \mathbb{Z}^+$. -/
theorem result1_sierpinski_rat {x y : ℚ} (hx : 0 < x) (hy : 0 < y) (hxy : x < y) :
    (x : ℝ) ^ (y : ℝ) = (y : ℝ) ^ (x : ℝ) ↔
      ∃ n : ℕ+, x = (1 + ((n : ℕ) : ℚ)⁻¹) ^ (n : ℕ) ∧
        y = (1 + ((n : ℕ) : ℚ)⁻¹) ^ ((n : ℕ) + 1) :=
  Rat.pnat_commPow_lt_iff hx hy hxy

/-- **Result 2 (elementwise form)** (`main.tex` lines 287–305):
for positive integers $x, y \in \mathbb{Z}^+$, $x^y = y^x$ holds if and only if $x = y$,
$(x, y) = (4, 2)$, or $(x, y) = (2, 4)$. -/
theorem result2_pow_iff {x y : ℕ+} :
    x ^ (y : ℕ) = y ^ (x : ℕ) ↔ x = y ∨ (x = 4 ∧ y = 2) ∨ (x = 2 ∧ y = 4) :=
  PNat.pow_eq_pow_comm_iff

/-- **Result 2 (solution-set form)** (`main.tex` lines 287–305):
the solution set of $x^y = y^x$ over $\mathbb{Z}^+$ is the union
$\{(a, a) \mid a \in \mathbb{Z}^+\} \cup \{(4, 2)\} \cup \{(2, 4)\}$. -/
theorem result2_pnat :
    PNat.commPowSolutions =
      {p : ℕ+ × ℕ+ | ∃ a : ℕ+, p = (a, a)} ∪ {(4, 2)} ∪ {(2, 4)} :=
  PNat.commPowSolutions_eq_union

/-- **Lemma 1(i)** (`main.tex` lines 431–432):
if $b \ge 3$ and $n \ge 2$ are positive integers, then $b^{n-1} > n$. -/
theorem lemma1_part1 {b n : ℕ+} (hb : 3 ≤ b) (hn : 2 ≤ n) :
    n < b ^ ((n : ℕ) - 1) := by
  rw [← PNat.coe_lt_coe, PNat.pow_coe]
  have hbN : 3 ≤ (b : ℕ) := hb
  have hnN : 2 ≤ (n : ℕ) := hn
  generalize hm : (n : ℕ) = m at hnN ⊢
  clear hm
  induction m, hnN using Nat.le_induction with
  | base =>
    norm_num
    omega
  | succ k hk ih =>
    have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [hsub, pow_succ]
    nlinarith

/-- **Lemma 1(ii)** (`main.tex` line 434):
for every positive integer $n \ge 3$, $2^{n-1} > n$. -/
theorem lemma1_part2 {n : ℕ+} (hn : 3 ≤ n) :
    n < (2 : ℕ+) ^ ((n : ℕ) - 1) := by
  rw [← PNat.coe_lt_coe, PNat.pow_coe, PNat.val_ofNat]
  have hnN : 3 ≤ (n : ℕ) := hn
  generalize hm : (n : ℕ) = m at hnN ⊢
  clear hm
  induction m, hnN using Nat.le_induction with
  | base =>
    decide
  | succ k hk ih =>
    have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [hsub, pow_succ]
    omega

/-- **Lemma 1(iii)** (`main.tex` line 436):
if $c \ge 2$ is a positive integer, then $c^n > n$ for every positive integer
$n \in \mathbb{Z}^+$. -/
theorem lemma1_part3 {c n : ℕ+} (hc : 2 ≤ c) :
    n < c ^ (n : ℕ) := by
  rw [← PNat.coe_lt_coe, PNat.pow_coe]
  have hcN : 2 ≤ (c : ℕ) := hc
  have hnN : 1 ≤ (n : ℕ) := n.pos
  generalize hm : (n : ℕ) = m at hnN ⊢
  clear hm
  induction m, hnN using Nat.le_induction with
  | base =>
    simp only [pow_one]
    omega
  | succ k hk ih =>
    rw [pow_succ]
    nlinarith

end Papers.arxiv_1112_3862
