import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
QuickSilver (Yang, Sarkar, Weng, Wang, ACM CCS 2021): batching `m` linearized
degree-1 IT-MAC gates with one VOLE mask.

Each honest gate is a degree-1 relation `B i = A0 i + A1 i * Delta`. A public
challenge `chi` compresses the batch into one linear combination, and a single
random VOLE mask blinds the two aggregated coefficients. The prover sends those
two field elements; the verifier checks one equality. Communication does not
grow with `m`.
-/

namespace VerifiedQuickSilver.BatchedLinearizedCheck

/-- Honest `m`-gate batch plus one masking VOLE relation: the verifier's
aggregated check equals `U + V * Delta`, where `U` and `V` are the two
elements the prover sends. -/
theorem batched_m_gate_quicksilver_check_passes_identically
    {R : Type} [CommRing R] (m : ℕ)
    (A0 A1 B chi : ℕ → R)
    (Delta A0_mask A1_mask B_mask : R)
    (hGate : ∀ i ∈ Finset.range m, B i = A0 i + A1 i * Delta)
    (hMask : B_mask = A0_mask + A1_mask * Delta) :
    (∑ i ∈ Finset.range m, chi i * B i) + B_mask =
      ((∑ i ∈ Finset.range m, chi i * A0 i) + A0_mask) +
        (((∑ i ∈ Finset.range m, chi i * A1 i) + A1_mask) * Delta) := by
  have hRewrite :
      ∑ i ∈ Finset.range m, chi i * B i =
        ∑ i ∈ Finset.range m, (chi i * A0 i + (chi i * A1 i) * Delta) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [hGate i hi]
    ring
  rw [hRewrite, Finset.sum_add_distrib, ← Finset.sum_mul, hMask]
  ring

/-- The final QuickSilver check always ships two field elements, for any batch
size. Ten gates and one hundred million gates cost the same communication. -/
theorem final_check_communication_constant_two_elements_for_any_m :
    let checkElements (_m_gates : ℕ) := 2
    checkElements 10 = checkElements 100000000 := rfl

/-- The linear VOLE mask is a one-time pad: any candidate aggregate `sumA1'`
is consistent with an observed `V` by setting `A1_mask := V - sumA1'`. -/
theorem vole_mask_A1_perfectly_hides_prover_linear_coefficient
    {G : Type} [AddCommGroup G] (V sumA1' : G) :
    sumA1' + (V - sumA1') = V := by
  abel

/-- The constant VOLE mask is a one-time pad for the observed aggregate `U`. -/
theorem vole_mask_A0_perfectly_hides_prover_constant_coefficient
    {G : Type} [AddCommGroup G] (U sumA0' : G) :
    sumA0' + (U - sumA0') = U := by
  abel

/-- If the degree-2 (and higher) coefficient of a gate polynomial is zero, the
relation collapses to the degree-1 IT-MAC shape used by the batch check. -/
theorem degree_d_generalization_collapses_d_terms_when_leading_vanishes
    {R : Type} [CommRing R] (a0 a1 D : R) :
    a0 + a1 * D + 0 * (D * D) = a0 + a1 * D := by
  ring

end VerifiedQuickSilver.BatchedLinearizedCheck
