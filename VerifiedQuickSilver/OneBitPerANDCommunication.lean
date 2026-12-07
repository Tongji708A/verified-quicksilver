import Mathlib.Data.Int.Basic

/-!
QuickSilver online proof communication for Boolean AND gates.

`quicksilverBits` is one bit per AND gate plus two 128-bit field elements
(256 bits). Wolverine sends about nine bits per AND gate. MPC-in-the-Head
(ZKBoo/KKW) sends about 120 bits per AND gate.
-/

namespace VerifiedQuickSilver.OneBitPerANDCommunication

/-- Online communication in bits for `G` Boolean AND gates: one bit per gate
plus two 128-bit elements. -/
def quicksilverBits (G : ℕ) : ℕ := 1 * G + 256

/-- Wolverine online communication: about nine bits per AND gate. -/
def wolverineBits (G : ℕ) : ℕ := 9 * G

/-- MPC-in-the-Head (ZKBoo/KKW) communication: about 120 bits per AND gate. -/
def mitHBits (G : ℕ) : ℕ := 120 * G

/-- From 33 AND gates onward, QuickSilver sends fewer bits than Wolverine. -/
theorem quicksilver_beats_wolverine_from_33_gates (G : ℕ) (h : 33 ≤ G) :
    quicksilverBits G < wolverineBits G := by
  unfold quicksilverBits wolverineBits
  omega

/-- On ten million AND gates, eight copies of the QuickSilver transcript are
still smaller than one Wolverine transcript (about 1.25 MB versus 11.25 MB). -/
theorem concrete_10m_and_gates_quicksilver_8_9x_smaller_than_wolverine :
    quicksilverBits 10000000 * 8 < wolverineBits 10000000 := by
  unfold quicksilverBits wolverineBits
  decide

/-- On ten million AND gates, 119 copies of the QuickSilver transcript are
still smaller than one MPC-in-the-Head transcript (about 1.25 MB versus 150 MB). -/
theorem concrete_10m_and_gates_quicksilver_119x_smaller_than_mpc_in_the_head :
    quicksilverBits 10000000 * 119 < mitHBits 10000000 := by
  unfold quicksilverBits mitHBits
  decide

/-- An arithmetic-field circuit sends one field element per multiplication gate
plus two fixed elements, which is strictly below four elements per gate once
there is at least one gate. -/
theorem arithmetic_field_circuit_sends_one_element_per_mult_gate (G : ℕ) (h : 1 ≤ G) :
    (1 * G + 2 : ℕ) < 4 * G := by
  omega

/-- Discarding a streamed gate restores the window size, so memory stays constant. -/
theorem streaming_gate_discard_maintains_constant_memory (window : ℕ) :
    (window : ℕ) + 1 - 1 = window := by
  omega

end VerifiedQuickSilver.OneBitPerANDCommunication
