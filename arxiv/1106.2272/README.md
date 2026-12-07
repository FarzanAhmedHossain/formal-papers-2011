# Soundness and Completeness of the Cirquent Calculus System CL6 for Computability Logic

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wenyan Xu and Sanyang Liu, *"Soundness and completeness of the cirquent calculus system CL6 for computability logic"* (`arXiv:1106.2272`), verified under standard Lean axioms with zero `sorry`s and zero external axioms.

In addition to all syntactic lemmas of Xu and Liu (Lemmas 1–9, Theorem 10, and the warm-up exercises), this formalization develops Computability Logic's static-game semantics and Hard-Play Machines (backed by `Mathlib.Computability.Partrec`) from first principles and proves Japaridze's soundness and completeness theorem for **CL2** on **CL6**-formulas directly under standard Lean axioms.

## Source & Attribution

- **Title**: *Soundness and completeness of the cirquent calculus system CL6 for computability logic*
- **Author(s)**: Wenyan Xu, Sanyang Liu
- **Copyright**: Copyright © 2011 Wenyan Xu, Sanyang Liu (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1106.2272 (`arXiv:1106.2272v1`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

All declarations live in `namespace Papers.arxiv_1106_2272`.

| Paper claim (`main.tex`) | Lean declaration | Module |
| :--- | :--- | :--- |
| Warm-up exercise (`main.tex:330-332`): **CL6** proves $p \to p \wedge p$ | `CL6.cl6_provable_elem_contraction`, `CL6.colValid_elem_contraction` | `CL6.lean`, `Completeness.lean` |
| Warm-up exercise (`main.tex:330-332`): **CL6** does not prove $P \to P \wedge P$ | `CL6.cl6_not_provable_gen_contraction`, `CL6.not_colValid_gen_contraction` | `BinaryTautology.lean`, `Completeness.lean` |
| Lemma 1 (`main.tex:362-365`): top-down truth preservation of **CL6** rules | `CL6.lemma_1`, `CL6.provable_isTautology` | `CL6.lean` |
| Lemma 2 (`main.tex:367-370`): bottom-up truth preservation of M, E, D, C, $\vee$, $\wedge$ | `CL6.lemma_2` | `CL6.lean` |
| Lemma 3 (`main.tex:372-375`): binarity and normal binarity preservation (sharp mix condition; see Formalization Notes) | `CL6.lemma_3`, `CL6.lemma_3_mix_top_down_binary_counterexample`, `CL6.lemma_3_mix_top_down_normal_counterexample` | `CL6.lean` |
| Lemma 4 (`main.tex:377-379`): bottom-up binarity and normal binarity preservation of weakening | `CL6.lemma_4` | `CL6.lean` |
| Lemma 5 (`main.tex:381-390`): closure of **CL6** provability under substitution | `CL6.lemma_5`, `CL6.provable_of_isInstance` | `CL6.lean` |
| Lemma 6 (`main.tex:392-399`): bidirectional binarity and normal binarity preservation of contraction | `CL6.lemma_6` | `CL6.lean` |
| Lemma 7 (`main.tex:401-662`): **CL6** provability $\iff$ instance of a binary tautology | `CL6.lemma_7`, `CL6.isInstanceOfBinaryTautology_of_provable`, `CL6.provable_of_binaryTautology` | `BinaryTautologyForward.lean`, `BinaryTautology.lean` |
| Lemma 8 (`main.tex:664-703`): instance of a binary tautology $\iff$ atomic-level instance of a normal binary tautology | `CL6.lemma_8`, `CL6.formula_isInstanceOfBinaryTautology_iff_normal_atomic` | `NormalBinary.lean` |
| Lemma 9 (`main.tex:705-794`): **CL2** provability on **CL6**-formulas $\iff$ instance of a binary tautology | `CL2.lemma_9` | `CL2.lean` |
| Soundness & completeness of **CL2** on **CL6**-formulas (`main.tex:802-804`, Japaridze 2006) | `CL2.cl2_sound_on_cl6`, `CL2.cl2_complete_on_cl6`, `CL2.cl2_sound_and_complete_cl6` | `Soundness.lean`, `Completeness.lean` |
| Theorem 10 (`main.tex:796-805`): **CL6** provability $\iff$ validity in Computability Logic | `CL6.theorem_10`, `CL6.theorem_10_uniform`, `CL6.theorem_10_ground_witness` | `Completeness.lean` |

## Module Structure

- `Papers/arxiv_1106_2272.lean` — Root entry point re-exporting all submodules.
- `Papers/arxiv_1106_2272/Syntax.lean` — **CL6**-formulas, **CL2**-formulas, models, substitutions, cirquents, elementarization, stability, binarity, and normal binarity.
- `Papers/arxiv_1106_2272/CL6.lean` — All eight **CL6** inference rules, Lemmas 1–6, top-down mix counterexamples, and positive warm-up $p \to p \wedge p$.
- `Papers/arxiv_1106_2272/BinaryTautologyForward.lean` — Forward ($\Rightarrow$) direction of Lemma 7.
- `Papers/arxiv_1106_2272/LiteralDecomposition.lean` — Stages 1–4 of the bottom-up decomposition for Lemma 7 ($\Leftarrow$).
- `Papers/arxiv_1106_2272/BinaryTautology.lean` — Stage 5 and full proof of Lemma 7, plus unprovability of $P \to P \wedge P$.
- `Papers/arxiv_1106_2272/NormalBinary.lean` — Normal binary tautology construction and Lemma 8.
- `Papers/arxiv_1106_2272/CL2.lean` — Deductive system **CL2** (Rules (a)–(c)) and Lemma 9.
- `Papers/arxiv_1106_2272/Runs.lean` — Runs, address filtering, delay relation, constant games, and static games.
- `Papers/arxiv_1106_2272/GameSemantics.lean` — Game operations ($\top$, $\bot$, $\neg$, $\wedge$, $\vee$, $\sqcap$, $\sqcup$), interpretations, `HPM` (using `Mathlib.Computability.Partrec`), countability of `HPM`, uniform validity, and **CoL** validity.
- `Papers/arxiv_1106_2272/Copycat.lean` — Prefix-incomparable leaf addresses and the primitive-recursive copycat HPM.
- `Papers/arxiv_1106_2272/Soundness.lean` — Uniform validity of atomic instances of normal binary tautologies and soundness of **CL6** and **CL2**.
- `Papers/arxiv_1106_2272/CountermodelGame.lean` — Two-move static matching games and the deterministic adversarial environment schedule.
- `Papers/arxiv_1106_2272/Completeness.lean` — Completeness of **CL2** on **CL6**-formulas via HPM diagonalization, Theorem 10, uniform strengthening, and ground witnesses.

## Formalization Notes

### Lemma 3 (`main.tex:372-375`, `arXiv:1106.2272`): Top-down mix requires disjoint general atoms

In `main.tex` (lines 372–375), Lemma 3 states that mix, exchange, duplication, $\vee$-introduction, and $\wedge$-introduction preserve binarity and normal binarity in both top-down and bottom-up directions. Because the mix rule (`main.tex:177-178`) places any two premise cirquents side by side without a side condition forbidding shared general atoms, the unrestricted top-down claim for mix does not hold when the two premises share a general atom:

- Mixing two copies of the normal binary axiom $(\langle \{0, 1\}\rangle, \langle P, \neg P\rangle)$ produces four occurrences of $P$, violating binarity (`Papers.arxiv_1106_2272.CL6.lemma_3_mix_top_down_binary_counterexample`).
- Mixing two copies of the normal binary cirquent $(\langle \{0\}\rangle, \langle P\rangle)$ remains binary but has two positive occurrences of $P$, violating normal binarity (`Papers.arxiv_1106_2272.CL6.lemma_3_mix_top_down_normal_counterexample`).

When the two premises have disjoint sets of general atoms (`Disjoint C₁.genAtoms C₂.genAtoms`), mix preserves both binarity and normal binarity in the top-down direction as well as unconditionally in the bottom-up direction. This sharp condition is formalized in `Papers.arxiv_1106_2272.CL6.lemma_3`, and matches how the paper itself applies Lemma 3 in the mix case of Lemma 7 (`main.tex:468-473`), where shared general atoms between the two premise binary tautologies are first renamed apart before mixing. All downstream results (Lemmas 7–9 and Theorem 10) hold unconditionally as stated.
