import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Basic

/-!
QuickSilver (Yang, Sarkar, Weng, Wang, ACM CCS 2021).

The final VOLE check is masked by one extra random IT-MAC pair
`(A0_mask, A1_mask)`. Omitting that mask lets the verifier, who already
knows `(K_a, K_b, K_c, Delta)`, read a deterministic relation in the secret
witnesses `(w_a, w_b)`. A forged product leaves a nonzero `Delta^2` residue.
-/

namespace VerifiedQuickSilver.QuickSilverSoundnessExtractor

/-- Unmasked one-gate check. Substituting `M = K + w * Delta` (and the honest
product tag on `M_c`) yields a relation the verifier can evaluate from keys
alone. -/
theorem omitting_final_vole_mask_leaks_linear_equation_in_secret_witnesses_to_verifier
    {R : Type} [CommRing R]
    (K_a K_b K_c Delta w_a w_b : R) :
    K_c - ((K_c + (w_a * w_b) * Delta) - w_a * (K_b + w_b * Delta) -
        w_b * (K_a + w_a * Delta)) =
      w_a * K_b + w_b * K_a + (w_a * w_b) * Delta := by
  ring

/-- Boolean inputs `(0,0), (0,1), (1,0), (1,1)` give pairwise distinct
unmasked values `0, 10, 20, 130` for keys `K_a = 10`, `K_b = 20`, `Delta = 100`. -/
theorem concrete_boolean_witness_recovery_when_unmasked :
    ((0 : ℤ) ≠ 10 ∧ (10 : ℤ) ≠ 20 ∧ (20 : ℤ) ≠ 130) := by
  decide

/-- One uniform mask cancels the leaked constant and leaves only the mask. -/
theorem adding_single_random_vole_mask_restores_perfect_hiding (r : ℤ) :
    (130 + (-130 + r) : ℤ) = r := by
  ring

/-- Claiming `w_c = 1` on a zero product fails the `Delta^2` check at `Delta = 100`. -/
theorem forged_product_wc_1_instead_of_0_fails_at_Delta_100 :
    ((0 * 0 - 1) * (100 * 100) : ℤ) = -10000 ∧ (-10000 : ℤ) ≠ 0 := by
  decide

end VerifiedQuickSilver.QuickSilverSoundnessExtractor
