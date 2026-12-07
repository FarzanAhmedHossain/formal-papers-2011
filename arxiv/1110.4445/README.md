# On the Applications of Cyclotomic Fields in Introductory Number Theory (`arXiv:1110.4445v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Kabalan Gaspard, *On the Applications of Cyclotomic Fields in Introductory Number Theory* (`arXiv:1110.4445v3`).

## Formalization Notes

The notes below document compiled-source statement and proof-step discrepancies encountered while formalizing `main.tex` (`arXiv:1110.4445v3`), together with their Lean counterexamples on canonical carriers and amended statements.

### 1. Boundary Prime $p = 3$ in Section 3, Case 2 ($p \equiv 3 \pmod 4$)

- **Source location**: `main.tex` (`arXiv:1110.4445v3`), Section 3, Case 2 (`p ≡ 3 (4)`), lines 879–1064 (specifically lines 929–937 and lines 1060–1063).
- **Note**: Under the paper's standing assumption that $p$ is an odd prime and Case 2's hypothesis $p \equiv 3 \pmod 4$, line 930 writes `"3 \mid p^2 - 1 since p \neq 3 (p \equiv 3 (4))"` and concludes that $24 \mid p^2 - 1$, that the constant term of $f(x)$ is $a_0 = -2$, that $f(i) = y_2 (1 + i^*)$ for $y_2 \in \mathbb{Z}$, and that lines 1060–1063,
  $$(a, b) = \left(\frac{i^*}{4}\bigl(p\, g(i)^2 - f(i)^2\bigr),\; \frac{1}{2}\, g(i) f(i)\right),$$
  yield an integer solution $(a, b) \in \mathbb{Z}^2$ to $x^2 - p y^2 = 1$. However, $p = 3$ satisfies $3 \equiv 3 \pmod 4$. At $p = 3$ ($\zeta = e^{2\pi i / 3}$, $p^* = -3$, $i^* = -i$), the unique integer polynomials of Lemma 3 are $f(x) = 2x + 1$ and $g(x) = \mp 1$:
  - $24 \nmid 3^2 - 1 = 8$, and $a_0 = f(0) = 1 \neq -2$;
  - $f(i) = 1 + 2i$ is not an integer multiple of $1 + i^* = 1 - i$;
  - the Case 2 expression above evaluates to $\bigl(-1 - \tfrac{3}{2} i,\; \mp\bigl(\tfrac{1}{2} + i\bigr)\bigr) \notin \mathbb{Z}^2$ for both sign choices of $\sqrt{-3}$.
- **Lean counterexamples** (`Papers/arxiv_1110_4445/PellCyclotomic.lean`):
  - `Papers.arxiv_1110_4445.ZMod.not_twentyFour_dvd_three_sq_sub_one`
  - `Papers.arxiv_1110_4445.ZMod.coeff_zero_dirichletPolyF_three_ne_neg_two`
  - `Papers.arxiv_1110_4445.ZMod.not_exists_int_aeval_I_dirichletPolyF_three`
  - `Papers.arxiv_1110_4445.Pell.not_exists_int_pellImagSign_aeval_I_three`
- **Formalization**: Adding the explicit hypothesis $3 < p$ makes every coefficient identity, Gaussian evaluation, and explicit solution formula of Case 2 hold verbatim (`Papers.arxiv_1110_4445.ZMod.twentyFour_dvd_sq_sub_one`, `Papers.arxiv_1110_4445.ZMod.coeff_zero_dirichletPolyF_of_mod_four_eq_three`, `Papers.arxiv_1110_4445.ZMod.coeff_dirichletPolyF_sub_eq_neg`, `Papers.arxiv_1110_4445.Pell.cyclotomicSolModFourThree`, and `Papers.arxiv_1110_4445.Pell.complexCast_cyclotomicSolModFourThree`). Combining $(2, 1)$ at $p = 3$ with Case 1 ($p \equiv 1 \pmod 4$) and amended Case 2 ($p \equiv 3 \pmod 4$, $3 < p$) yields an explicit non-trivial solution for every odd prime $p$ (`Papers.arxiv_1110_4445.Pell.cyclotomicOddPrimeSol`).

### 2. Odd-Prime Requirement in the Composite $pq$ Cyclotomic Decomposition (Section 3)

- **Source location**: `main.tex` (`arXiv:1110.4445v3`), Section 3, lines 1068–1094.
- **Note**: For general square-free $d = \prod_{k=1}^r p_k$ factored into rational primes, lines 1071–1094 consider $d = pq$ for distinct primes $p$ and $q$ inside $\mathbb{Q}(\zeta_{pq})$ and state that $4 m_{pq}(x) = f(x)^2 \pm pq\, g(x)^2$ for some $f(x), g(x) \in \mathbb{Z}[x]$. While the cyclotomic polynomial identity $m_{pq}(x)(x^p - 1)(x^q - 1) = (x^{pq} - 1)(x - 1)$ and the irreducibility of $m_{pq}(x)$ hold for all distinct primes (`Papers.arxiv_1110_4445.ZMod.cyclotomic_mul_prime_mul` and `Papers.arxiv_1110_4445.ZMod.irreducible_cyclotomic_mul_prime`), the quadratic Gauss decomposition requires both $p$ and $q$ to be odd primes ($p \neq 2$, $q \neq 2$). When $p = 2$ and $q = 3$ ($d = 6$, square-free), $\mathbb{Q}(\zeta_6) = \mathbb{Q}(\zeta_3)$ does not contain $\sqrt{\pm 6}$, and $4 \Phi_6(X) = 4(X^2 - X + 1)$ cannot be written as $f(X)^2 - 6 g(X)^2$ or $f(X)^2 + 6 g(X)^2$ in $\mathbb{Z}[X]$.
- **Lean counterexample** (`Papers/arxiv_1110_4445/PellCyclotomic.lean`):
  - `Papers.arxiv_1110_4445.ZMod.not_exists_four_mul_cyclotomic_six_eq_sq_pm_six_mul_sq`
- **Formalization**: Restricting to distinct odd primes $p \neq 2$ and $q \neq 2$ gives $\sqrt{(-1)^{(pq-1)/2} pq} = g_p(\zeta^q) g_q(\zeta^p) \in \mathbb{Z}[\zeta_{pq}]$ and establishes $4 \Phi_{pq}(X) = f(X)^2 - (-1)^{(pq-1)/2} pq\, g(X)^2$ in $\mathbb{Z}[X]$ (`Papers.arxiv_1110_4445.ZMod.exists_four_mul_cyclotomic_mul_prime_eq_sq_sub`).

### 3. Auxiliary Square Root $\theta$ in the Proof of Lemma 3

- **Source location**: `main.tex` (`arXiv:1110.4445v3`), Section 3, proof of Lemma 3, lines 692–694.
- **Note**: The proof defines $\theta = \zeta^{(p^2 - 1)/8} \prod_{k=1}^{(p-1)/2} (1 - \zeta^k)^2$ and states $\theta^2 = p^* = (-1)^{(p-1)/2} p$. Because the product already squares $(1 - \zeta^k)$, squaring $\theta$ produces fourth powers $(1 - \zeta^k)^4$; at $p = 3$ and $\zeta = e^{2\pi i / 3}$, $\theta = \zeta(1 - \zeta)^2 = -3\zeta^2$ has $\theta^2 = 9\zeta \neq -3 = p^*$.
- **Lean counterexample** (`Papers/arxiv_1110_4445/GaussDirichletPoly.lean`):
  - `Papers.arxiv_1110_4445.ZMod.pow_mul_prod_one_sub_sq_three_sq_ne_oddPrimeDiscriminant`
- **Formalization**: Using the algebraic quadratic Gauss sum $g_p(\zeta) = \sum_{a \in \mathbb{Z}/p\mathbb{Z}} \left(\frac{a}{p}\right) \zeta^a \in \mathcal{O}_K$ gives $g_p(\zeta)^2 = p^*$, establishing the statement of Lemma 3 unchanged for every odd prime $p$ and every square root $\theta \in K$ of $p^*$ (`Papers.arxiv_1110_4445.ZMod.existsUnique_gaussDirichletPoly_decomp` and `Papers.arxiv_1110_4445.ZMod.existsUnique_gaussDirichletPoly_decomp_complex`).

### 4. Power-of-Two Exponents in the Introductory Odd-Prime Reduction (Section 2)

- **Source location**: `main.tex` (`arXiv:1110.4445v3`), Section 2, lines 465–470.
- **Note**: When reducing $x^n + y^n = z^n$ ($n \ge 3$) to odd prime exponents, line 468 writes `"where p is an odd prime dividing n (exists since n ≥ 3)"`. Powers of $2$ with $n \ge 4$ (such as $n = 4$) have no odd prime divisor.
- **Lean counterexample** (`Papers/arxiv_1110_4445/RegularFermat.lean`):
  - `Papers.arxiv_1110_4445.IsCyclotomicExtension.Rat.not_exists_odd_prime_dvd_four`
- **Formalization**: Every $n \ge 3$ is divisible either by $4$ or by an odd prime $p$. Combining the power-substitution step for odd prime divisors with Fermat's $n = 4$ descent (`fermatLastTheoremFour`) proves the stated equivalence between Fermat's Last Theorem for all $n \ge 3$ and for all odd primes $p$ unconditionally (`Papers.arxiv_1110_4445.IsCyclotomicExtension.Rat.fermatLastTheoremWith_int_forall_ge_three_iff`).

## Source & Attribution

- **Title**: On the Applications of Cyclotomic Fields in Introductory Number Theory
- **Author**: Kabalan Gaspard
- **Copyright**: Copyright © 2011–2012 Kabalan Gaspard (retained under the Creative Commons license below)
- **Source**: https://arxiv.org/abs/1110.4445 — formalized version `arXiv:1110.4445v3` (`main.tex`, dated June 22, 2011, re-edited February 11–13, 2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`) — https://creativecommons.org/licenses/by/3.0/ (legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed under `CC BY 3.0` on an "AS IS" basis without warranties or conditions of any kind, and subject to the limitation of liability in Sections 5–6 of the `CC BY 3.0` legal code (https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_1110_4445/`, together with this `README.md`, constitute an AI-generated formalization adapted from the source preprint `arXiv:1110.4445v3` by translating and formalizing its mathematical definitions, lemmas, propositions, and theorems in Lean 4. No endorsement by or affiliation with the original author is implied.

## Mathematical Scope

Every definition, proposition, lemma, theorem, and explicit Pell construction in `main.tex` (`arXiv:1110.4445v3`) is formalized with zero `sorry`s in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound` only — zero external `megatheorem` axioms and zero conditional conjecture hypotheses), all scoped under `namespace Papers.arxiv_1110_4445`:

1. **Primary elements and real units in prime cyclotomic fields (Section 1)**:
   - Formalized both for arbitrary number fields `K` satisfying `IsCyclotomicExtension {p} ℚ K` (with ring of integers `𝓞 K`) and concretely on `Papers.arxiv_1110_4445.Complex.primeCyclotomicField p = ℚ(e^{2πi/p}) ⊆ ℂ`.
   - Establishes the cyclic Galois group `Gal(K/ℚ) ≃* (ℤ/pℤ)ˣ` of order `p - 1`, the integral power basis `{1, ζ, ..., ζ^{p-2}}` of `𝓞 K`, the classification of roots of unity in `𝓞 K` as `±ζ^i`, the equivalence of `TauCeti.IsEisensteinPrimary` with congruence to a rational integer modulo `(1 - ζ_p)^2` for elements prime to `p` (Definition 1, plus the `p = 3` associate prime example `±(4 + 3ω)`), the unique primary multiple `ζ_p^k α` modulo `p` (Proposition 1), the unit-conjugate quotient `u / conj u = ζ^t` (Lemma 1), and the equivalence between real units and primary units in `𝓞 K` (Theorem 1, illustrated at `p = 5` on the non-trivial real unit `ζ_5 + ζ_5^4`).
2. **First case of Fermat's Last Theorem for regular primes $p > 3$ (Section 2)**:
   - Establishes the equivalence of Fermat's Last Theorem for all exponents `n ≥ 3` with odd prime exponents `p` (combining prime-divisor power substitutions with Fermat's `n = 4` descent), the cyclotomic factorization `x^p + y^p = ∏_{i=0}^{p-1} (x + ζ^i y)` in `𝓞 K`, pairwise-coprime scaling, pairwise coprimality of the principal ideals `(x_0 + ζ^i y_0)` and `(x_0 + ζ^j y_0)` for `i ≢ j (mod p)` (Lemma 2), and Kummer's proof via real primary units that for every prime `p > 3` with `p ∤ classNumber K`, `x_0^p + y_0^p = z_0^p` implies `p ∣ x_0 y_0 z_0` (instantiated unconditionally at `p = 5`, where `classNumber ℚ(ζ_5) = 1`, alongside the `p = 3` companion result).
3. **Dirichlet's cyclotomic solution to Pell's equation (Section 3)**:
   - Formalizes the Gauss–Dirichlet polynomials `q_{±1}(X) = 2 Φ_{p, ±}(ζ; X)`, proves their unique decomposition `q_{±1}(X) = f(X) ± √(p^*) g(X)` with canonical integer polynomials `f, g ∈ ℤ[X]` (`dirichletPolyF p`, `dirichletPolyG p`, Lemma 3), and proves `4 Φ_p(X) = f(X)^2 - p^* g(X)^2`, `4p = f(1)^2 - p^* g(1)^2`, and `p ξ_1^2 - (-1)^{(p-1)/2} y_1^2 = 4`.
   - Constructs explicit non-trivial integer solutions (`Pell.Solution₁ p`, `y ≠ 0`) matching the paper's closed-form expressions for Case 1 (`p ≡ 1 (mod 8)` and `p ≡ 5 (mod 8)`, verified at `p = 5` giving `(9, -4)`) and Case 2 (`p ≡ 3 (mod 4)` with `p > 3`, verified at `p = 7` giving `(8, -3)` and `p = 11` giving `(10, 3)`), documents and repairs the boundary prime `p = 3` in Case 2 and the odd-prime requirement on the composite `p q` Gauss identity `4 Φ_{pq}(X) = f(X)^2 - (-1)^{(pq-1)/2} p q g(X)^2` (see `## Formalization Notes`), assembles a uniform non-trivial solution `Papers.arxiv_1110_4445.Pell.cyclotomicOddPrimeSol` for every odd prime `p`, and formalizes the Ireland–Rosen structure theorem for `Pell.Solution₁ d` (`1 < d` squarefree, including `d = 2`).

## Section-to-Module Mapping

All declarations live under `namespace Papers.arxiv_1110_4445`:

| Paper section (`main.tex`) | Lean module | Key declarations (under `Papers.arxiv_1110_4445`) |
|:--- |:--- |:--- |
| Intro & Section 1: Primary elements in $\mathcal{O}_K$ (lines 70–448; Def. 1, Prop. 1, Lem. 1, Thm. 1) | `Papers/arxiv_1110_4445/PrimaryUnits.lean` | `Complex.primeCyclotomicField`, `IsPrimitiveRoot.isEisensteinPrimary_iff_of_isCoprime_natCast`, `IsPrimitiveRoot.exists_isEisensteinPrimary_toIntegerUnit_zpow_mul`, `IsPrimitiveRoot.exists_div_complexConj_eq_zpow`, `IsPrimitiveRoot.unit_mem_maximalRealSubfield_iff_isEisensteinPrimary` |
| Section 2: Application to a Special Case of Fermat's Last Theorem (lines 450–635; Eq. (2.1)–(2.2), Lem. 2, regular-prime first case) | `Papers/arxiv_1110_4445/RegularFermat.lean` | `IsCyclotomicExtension.Rat.fermatLastTheoremWith_int_forall_ge_three_iff`, `IsPrimitiveRoot.isCoprime_span_intCast_add_zpow_mul`, `IsCyclotomicExtension.Rat.dvd_mul_of_pow_add_pow_eq_pow_of_not_dvd_classNumber`, `Complex.five_dvd_mul_of_pow_five_add_pow_five_eq_pow_five` |
| Section 3 (Part 1): Gauss–Dirichlet polynomials and Pell's equation for $p \equiv 1 \pmod 4$ (lines 636–876; Lem. 3, Eq. (3.1)–(3.3), Case 1) | `Papers/arxiv_1110_4445/GaussDirichletPoly.lean` | `ZMod.gaussDirichletPolyRes`, `ZMod.dirichletPolyF`, `ZMod.dirichletPolyG`, `ZMod.existsUnique_gaussDirichletPoly_decomp`, `ZMod.prime_mul_dirichletXiOne_sq_sub_pow_mul_dirichletYOne_sq`, `Pell.cyclotomicSolModEightOne`, `Pell.cyclotomicSolModEightFive` |
| Section 3 (Part 2): Pell's equation for $p \equiv 3 \pmod 4$, composite $pq$ identities, and group structure (lines 647–655, 879–1109; Eq. (3.4), Case 2) | `Papers/arxiv_1110_4445/PellCyclotomic.lean` | `ZMod.coeff_dirichletPolyF_sub_eq_neg`, `ZMod.aeval_I_dirichletPolyF`, `Pell.cyclotomicSolModFourThree`, `Pell.complexCast_cyclotomicSolModFourThree`, `Pell.cyclotomicOddPrimeSol`, `ZMod.exists_four_mul_cyclotomic_mul_prime_eq_sq_sub`, `Pell.infinite_and_zpow_structure_of_squarefree` |

## Verification

From the repository root:

```bash
lake build --no-ansi -q Papers.arxiv_1110_4445.PrimaryUnits Papers.arxiv_1110_4445.RegularFermat Papers.arxiv_1110_4445.GaussDirichletPoly Papers.arxiv_1110_4445.PellCyclotomic
lake exe runLinter --no-build Papers.arxiv_1110_4445.PrimaryUnits Papers.arxiv_1110_4445.RegularFermat Papers.arxiv_1110_4445.GaussDirichletPoly Papers.arxiv_1110_4445.PellCyclotomic
lake exe axioms --module Papers.arxiv_1110_4445.PrimaryUnits --module Papers.arxiv_1110_4445.RegularFermat --module Papers.arxiv_1110_4445.GaussDirichletPoly --module Papers.arxiv_1110_4445.PellCyclotomic
```
