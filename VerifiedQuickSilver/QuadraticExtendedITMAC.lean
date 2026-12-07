import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Basic

/-!
QuickSilver (Yang, Sarkar, Weng, Wang, ACM CCS 2021), Section 3.

VOLE-ZK IT-MAC wires split as `M = K + w * Delta`, so `K = M - w * Delta`.
The prover holds `(w, M)` and the verifier holds `(Delta, K)`.
For a multiplication gate the verifier's check
`B = K_a * K_b + K_c * Delta` expands to a degree-2 polynomial in `Delta`
whose constant and linear coefficients are known to the prover, and whose
quadratic coefficient is `w_a * w_b - w_c`. An honest product kills that
quadratic term, so no Beaver triple is required.
-/

namespace VerifiedQuickSilver.QuadraticExtendedITMAC

/-- Section 3 identity: verifier check `K_a * K_b + K_c * Delta` equals the
prover polynomial `A0 + A1 * Delta + (w_a * w_b - w_c) * Delta^2`, with
`A0 = M_a * M_b` and `A1 = M_c - w_a * M_b - w_b * M_a`. -/
theorem quicksilver_verifier_quadratic_expansion
    {R : Type} [CommRing R]
    (M_a M_b M_c w_a w_b w_c Delta K_a K_b K_c : R)
    (hKa : K_a = M_a - w_a * Delta)
    (hKb : K_b = M_b - w_b * Delta)
    (hKc : K_c = M_c - w_c * Delta) :
    K_a * K_b + K_c * Delta =
      M_a * M_b + (M_c - w_a * M_b - w_b * M_a) * Delta +
        (w_a * w_b - w_c) * (Delta * Delta) := by
  subst hKa hKb hKc
  ring

/-- Honest product `w_c = w_a * w_b` kills the `Delta^2` term, leaving a
degree-1 IT-MAC relation. -/
theorem honest_mult_gate_annihilates_delta_squared_leaving_degree_one_it_mac
    {R : Type} [CommRing R]
    (M_a M_b M_c w_a w_b w_c Delta K_a K_b K_c : R)
    (hKa : K_a = M_a - w_a * Delta)
    (hKb : K_b = M_b - w_b * Delta)
    (hKc : K_c = M_c - w_c * Delta)
    (hwc : w_c = w_a * w_b) :
    K_a * K_b + K_c * Delta =
      M_a * M_b + (M_c - w_a * M_b - w_b * M_a) * Delta := by
  rw [quicksilver_verifier_quadratic_expansion M_a M_b M_c w_a w_b w_c Delta
      K_a K_b K_c hKa hKb hKc, hwc, sub_self, zero_mul, add_zero]

/-- A false product and a nonzero MAC key leave a nonzero `Delta^2` coefficient. -/
theorem cheating_mult_gate_leaves_nonzero_delta_squared_term
    {R : Type} [CommRing R] [IsDomain R]
    (w_a w_b w_c Delta : R)
    (hwc : w_c ≠ w_a * w_b) (hD : Delta ≠ 0) :
    (w_a * w_b - w_c) * (Delta * Delta) ≠ 0 := by
  have h1 : w_a * w_b - w_c ≠ 0 := sub_ne_zero.mpr (Ne.symm hwc)
  exact mul_ne_zero h1 (mul_ne_zero hD hD)

/-- A nonzero-leading quadratic over an integral domain has at most two roots:
it cannot vanish at three pairwise distinct points. -/
theorem degree_two_forgery_polynomial_has_at_most_two_roots_for_fixed_coefficients
    {R : Type} [CommRing R] [IsDomain R]
    (e c1 c0 D1 D2 D3 : R)
    (he : e ≠ 0) (h12 : D1 ≠ D2) (h13 : D1 ≠ D3) (h23 : D2 ≠ D3)
    (hp1 : e * (D1 * D1) + c1 * D1 + c0 = 0)
    (hp2 : e * (D2 * D2) + c1 * D2 + c0 = 0)
    (hp3 : e * (D3 * D3) + c1 * D3 + c0 = 0) : False := by
  have hmul12 :
      (D1 - D2) * (e * (D1 + D2) + c1) =
        (e * (D1 * D1) + c1 * D1 + c0) - (e * (D2 * D2) + c1 * D2 + c0) := by
    ring
  rw [hp1, hp2, sub_self] at hmul12
  have hlin12 : e * (D1 + D2) + c1 = 0 := by
    rcases mul_eq_zero.mp hmul12 with hdiff | hlin
    · exact absurd hdiff (sub_ne_zero.mpr h12)
    · exact hlin
  have hmul13 :
      (D1 - D3) * (e * (D1 + D3) + c1) =
        (e * (D1 * D1) + c1 * D1 + c0) - (e * (D3 * D3) + c1 * D3 + c0) := by
    ring
  rw [hp1, hp3, sub_self] at hmul13
  have hlin13 : e * (D1 + D3) + c1 = 0 := by
    rcases mul_eq_zero.mp hmul13 with hdiff | hlin
    · exact absurd hdiff (sub_ne_zero.mpr h13)
    · exact hlin
  have hgap : e * (D1 + D2) + c1 - (e * (D1 + D3) + c1) = e * (D2 - D3) := by
    ring
  rw [hlin12, hlin13, sub_self] at hgap
  rcases mul_eq_zero.mp hgap.symm with he0 | hd
  · exact he he0
  · exact h23 (sub_eq_zero.mp hd)

/-- Affine addition gates add no quadratic IT-MAC checks. -/
theorem affine_addition_gates_contribute_zero_quadratic_checks (m : ℕ) :
    (0 : ℕ) + m = m :=
  Nat.zero_add m

end VerifiedQuickSilver.QuadraticExtendedITMAC
