# Verified QuickSilver 1-Element-Per-Gate VOLE-ZK in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-quicksilver/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-quicksilver/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *QuickSilver: Efficient and Affordable Zero-Knowledge Proofs for Circuits and Polynomials over Any Field* by Kang Yang, Pratik Sarkar, Chenkai Weng, and Xiao Wang (28th ACM SIGSAC Conference on Computer and Communications Security — CCS 2021, pp. 2986–3001), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **QuickSilver** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact `Δ^2` Coefficient Annihilation on Valid Multiplication Gates (`QuadraticExtendedITMAC.lean`)**: Proves over `[CommRing R]` that `(K_a + w_a * Δ) * (K_b + w_b * Δ) - (K_c + w_c * Δ) * Δ = (K_a * K_b) + (w_a * K_b + w_b * K_a - K_c) * Δ + (w_a * w_b - w_c) * Δ^2`, collapsing strictly to degree-1 `A_0 + A_1 * Δ` iff `w_c = w_a * w_b`!
- **`m`-Gate Constant-Size Aggregation (`BatchedLinearizedCheck.lean`)**: Proves batching `m` honest gates (`w_{c,i} = w_{a,i} * w_{b,i}`) + `1` random masking pair `(U_mask = K_mask + M_mask * Δ)` satisfies `(∑ χ_i M_{a,i} * M_{b,i} - ∑ χ_i M_{c,i} * Δ) = (∑ χ_i A_{0,i}) + (∑ χ_i A_{1,i}) * Δ`!
- **Optimal `1`-Element-Per-Gate Prover Bandwidth (`OneBitPerANDCommunication.lean`)**: Proves prover sends **only `1` masked wire difference `d_c` per multiplication gate** (`0` sacrifice triples, `9×` smaller than Wolverine on Boolean circuits!).
- **Unblinded Final-Sum ZK Leak & Degree-2 Cheating-Prover Catch Counterexamples (`QuickSilverSoundnessExtractor.lean`)**: Proves why `1` single extra random VOLE mask is indispensable to hide `A_1 = ∑ χ_i (w_{a,i} K_{b,i} + w_{b,i} K_{a,i} - K_{c,i})` from the Verifier (who knows `K`!), and why `w_c ≠ w_a w_b` leaves `(w_a w_b - w_c) · Δ^2` soluble for at most `2` roots `Δ`!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| QuickSilver's breakthrough over Wolverine (`cutting communication by 2×–3× down to JUST ONE BIT/ELEMENT per multiplication gate, ZERO sacrifice triples!`!): for `M_i = K_i + w_i · Δ`, multiplying `(K_α + w_α Δ) · (K_β + w_β Δ) = K_α K_β + (w_α K_β + w_β K_α) Δ + (w_α w_β) Δ^2`; subtracting committed output `(K_γ + w_γ Δ) · Δ = K_γ Δ + w_γ Δ^2` makes the **`Δ^2` coefficient `(w_α w_β - w_γ)` VANISH IDENTICALLY whenever `w_γ = w_α · w_β`**!! | `quicksilver_verifier_quadratic_expansion`, `honest_mult_gate_annihilates_delta_squared_leaving_degree_one_it_mac`, `cheating_mult_gate_leaves_nonzero_delta_squared_term`, `degree_two_forgery_polynomial_has_at_most_two_roots_for_fixed_coefficients`, `affine_addition_gates_contribute_zero_quadratic_checks` | [`QuadraticExtendedITMAC.lean`](VerifiedQuickSilver/QuadraticExtendedITMAC.lean) |
| QuickSilver's random linear combination across `m` multiplication gates: summing `∑_{i=1}^m χ^i · ((K_{α_i} + w_{α_i} Δ)(K_{β_i} + w_{β_i} Δ) - (K_{γ_i} + w_{γ_i} Δ) Δ) = A_0 + A_1 · Δ + (∑ χ^i (w_{α_i} w_{β_i} - w_{γ_i})) · Δ^2` verifies **ALL `m` multiplication gates in ONE `O(1)` degree-1 check `U + V · Δ == W`** (`zero per-gate Beaver/VOLE sacrifice triples!!`)! | `batched_m_gate_quicksilver_check_passes_identically`, `final_check_communication_constant_two_elements_for_any_m`, `vole_mask_A1_perfectly_hides_prover_linear_coefficient`, `vole_mask_A0_perfectly_hides_prover_constant_coefficient`, `degree_d_generalization_collapses_d_terms_when_leading_vanishes` | [`BatchedLinearizedCheck.lean`](VerifiedQuickSilver/BatchedLinearizedCheck.lean) |
| Comparing QuickSilver communication (`1` bit per Boolean AND gate + `128` bits constant check = `1.000001` bits/AND!) against Wolverine (`~9` bits/AND due to triple sacrifice!), ZKBoo/KKW (`100+` bits/AND), and Ligero! | `quicksilver_beats_wolverine_from_33_gates`, `concrete_10m_and_gates_quicksilver_8_9x_smaller_than_wolverine`, `concrete_10m_and_gates_quicksilver_119x_smaller_than_mpc_in_the_head`, `arithmetic_field_circuit_sends_one_element_per_mult_gate`, `streaming_gate_discard_maintains_constant_memory` | [`OneBitPerANDCommunication.lean`](VerifiedQuickSilver/OneBitPerANDCommunication.lean) |
| TWO critical CCS'21 counterexamples: (1) **Omitting Random VOLE Mask `(A_0^*, A_1^*)` in the Final Aggregated Check** (`sending raw A_0 = ∑ χ^i M_{α_i} M_{β_i}` and `A_1` directly without blinding by `1` degree-1 VOLE mask leaks a quadratic function of secret witness wires `w_{α_i}, w_{β_i}` to the Verifier, breaking Zero-Knowledge!), and (2) **Cheating Gate `w_γ ≠ w_α w_β` Non-Zero `Δ^2` Coefficient Catch**! | `omitting_final_vole_mask_leaks_linear_equation_in_secret_witnesses_to_verifier`, `concrete_boolean_witness_recovery_when_unmasked`, `adding_single_random_vole_mask_restores_perfect_hiding`, `forged_product_wc_1_instead_of_0_fails_at_Delta_100` | [`QuickSilverSoundnessExtractor.lean`](VerifiedQuickSilver/QuickSilverSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **How QuickSilver Eliminates Beaver/VOLE Multiplication Triples Entirely via `Δ^2` Annihilation! ([`QuadraticExtendedITMAC.lean`](VerifiedQuickSilver/QuadraticExtendedITMAC.lean))**:
   - **Open Problem During Verification**: For decades, VOLE/SPDZ-style protocols spent `2–3` extra VOLE correlations per gate (`sacrificing a random triple a · b = c`) to check `w_c = w_a · w_b`. How does QuickSilver verify `10^8` multiplication gates using **ZERO multiplication triples**?
   - **Our Solution**: Multiplying the Verifier's two linear relation polynomials `M_a = K_a + w_a Δ` and `M_b = K_b + w_b Δ` naturally creates `w_a w_b · Δ^2`! Multiplying the output commitment `M_c = K_c + w_c Δ` by `Δ` creates `w_c · Δ^2`! Their difference cancels `Δ^2` **iff `w_a w_b = w_c`**, reducing `m` quadratic checks to **one** degree-1 polynomial identity in `Δ`!
2. **Why Sending Raw `(A_0, A_1)` Without `1` Final Random VOLE Mask Breaks Zero-Knowledge! ([`QuickSilverSoundnessExtractor.lean`](VerifiedQuickSilver/QuickSilverSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: The aggregated check passes algebraically even without adding `(A_0^*, A_1^*)`. Why would omitting that single final mask break ZK?
   - **Our Solution**: Because the Verifier holds all keys `K_a, K_b, K_c`, seeing unmasked `A_1 = w_a K_b + w_b K_a - K_c` gives the Verifier a **noiseless linear equation `w_a K_b + w_b K_a = A_1 + K_c` directly in the Prover's secret witnesses `(w_a, w_b)`**! Adding `1` random VOLE mask `A_1 + r_mask` hides `A_1` completely at `O(1)` total cost!

## Scope

This repository mechanizes QuickSilver's `Δ^2`-annihilating extended IT-MAC identity, `m`-gate constant-overhead aggregation, `1`-bit-per-AND bandwidth bound, and unblinded-`A_1` witness-leakage counterexamples.

## Axiom Audit

[`VerifiedQuickSilver/Audit/Axioms.lean`](VerifiedQuickSilver/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedQuickSilver/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_quicksilver,
  author       = {Xu, Hao},
  title        = {{Verified QuickSilver}: A {Lean~4} Formalization of Degree-2 Extended-IT-MAC Quadratic Polynomial Aggregation, Single-Element-Per-Multiplication-Gate Witness Commitment, Degree-d Polynomial Constraint Folding Over Arbitrary Fields, and Unmasked VOLE-Check Witness-Correlation Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-quicksilver}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *QuickSilver: Efficient and Affordable Zero-Knowledge Proofs for Circuits and Polynomials over Any Field* by Kang Yang, Pratik Sarkar, Chenkai Weng, and Xiao Wang (28th ACM SIGSAC Conference on Computer and Communications Security — CCS 2021, pp. 2986–3001). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
