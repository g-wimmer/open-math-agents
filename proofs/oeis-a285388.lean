import OMAStatements.S_oeis_a285388
import Mathlib

namespace A285388lem

open Finset

theorem choose_two_step (m : ℕ) :
    (m + 1 : ℚ) * Nat.cast (Nat.choose (2 * m + 2) (m + 1))
      = 2 * (2 * m + 1) * Nat.cast (Nat.choose (2 * m) m) := by
  have hc1n : Nat.choose (2 * m + 2) (m + 1) * Nat.factorial (m + 1) * Nat.factorial (m + 1)
      = Nat.factorial (2 * m + 2) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 ≤ 2 * m + 2)
    rw [show (2 * m + 2) - (m + 1) = m + 1 by omega] at h
    exact h
  have hc2n : Nat.choose (2 * m) m * Nat.factorial m * Nat.factorial m
      = Nat.factorial (2 * m) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
    rw [show 2 * m - m = m by omega] at h
    exact h
  have key1 : (Nat.cast (Nat.choose (2 * m + 2) (m + 1)) : ℚ)
      * (Nat.cast (Nat.factorial (m + 1)) : ℚ) * (Nat.cast (Nat.factorial (m + 1)) : ℚ)
      = (Nat.cast (Nat.factorial (2 * m + 2)) : ℚ) := by exact_mod_cast hc1n
  rw [mul_assoc] at key1
  have key2 : (Nat.cast (Nat.choose (2 * m) m) : ℚ)
      * (Nat.cast (Nat.factorial m) : ℚ) * (Nat.cast (Nat.factorial m) : ℚ)
      = (Nat.cast (Nat.factorial (2 * m)) : ℚ) := by exact_mod_cast hc2n
  have hF : (Nat.cast (Nat.factorial (m + 1)) : ℚ)
      = (m + 1 : ℚ) * Nat.cast (Nat.factorial m) := by exact_mod_cast (Nat.factorial_succ m)
  have hT : (Nat.cast (Nat.factorial (2 * m + 2)) : ℚ)
      = (2 * m + 2 : ℚ) * (2 * m + 1) * Nat.cast (Nat.factorial (2 * m)) := by
    have hn : Nat.factorial (2 * m + 2) = (2 * m + 2) * (2 * m + 1) * Nat.factorial (2 * m) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      ring
    exact_mod_cast hn
  have hT2 : (Nat.cast (Nat.factorial (2 * m + 2)) : ℚ)
      = 2 * (m + 1) * (2 * m + 1) * Nat.cast (Nat.factorial (2 * m)) := by
    rw [hT]
    ring
  apply (mul_right_inj' (by positivity : (m + 1 : ℚ) ^ 2 * (Nat.cast (Nat.factorial m)) ^ 2 ≠ 0)).mp
  calc ((m + 1 : ℚ) ^ 2 * (Nat.cast (Nat.factorial m)) ^ 2)
        * ((m + 1 : ℚ) * Nat.cast (Nat.choose (2 * m + 2) (m + 1)))
      = (m + 1 : ℚ) * Nat.cast (Nat.choose (2 * m + 2) (m + 1))
        * (Nat.cast (Nat.factorial (m + 1))) ^ 2 := by rw [hF]; ring
    _ = (m + 1 : ℚ) * Nat.cast (Nat.choose (2 * m + 2) (m + 1))
        * (Nat.cast (Nat.factorial (m + 1)) * Nat.cast (Nat.factorial (m + 1))) := by rw [pow_two]
    _ = (m + 1 : ℚ) * Nat.cast (Nat.factorial (2 * m + 2)) := by rw [mul_assoc, key1]
    _ = (m + 1 : ℚ) * (2 * (m + 1) * (2 * m + 1) * Nat.cast (Nat.factorial (2 * m))) := by rw [hT2]
    _ = 2 * (2 * m + 1) * (m + 1 : ℚ) ^ 2 * Nat.cast (Nat.factorial (2 * m)) := by ring
    _ = 2 * (2 * m + 1) * (m + 1 : ℚ) ^ 2
        * (Nat.cast (Nat.choose (2 * m) m) * Nat.cast (Nat.factorial m) * Nat.cast (Nat.factorial m)) := by
        rw [← key2]
    _ = ((m + 1 : ℚ) ^ 2 * (Nat.cast (Nat.factorial m)) ^ 2)
        * (2 * (2 * m + 1) * Nat.cast (Nat.choose (2 * m) m)) := by
        rw [pow_two]
        ring

theorem sum_half (m : ℕ) :
    Finset.sum (range m)
      (fun k => (Nat.cast (Nat.choose (2 * k) k) : ℚ) / (4 : ℚ) ^ k)
      = (m : ℚ) * Nat.cast (Nat.choose (2 * m) m) / (2 : ℚ) ^ (2 * m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [sum_range_succ, ih]
      cases m with
      | zero => norm_num
      | succ m =>
          rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
            show 2 * (m + 1 + 1) - 1 = 2 * (m + 1) + 1 by omega]
          have h4 : (4 : ℚ) ^ (m + 1) = (2 : ℚ) ^ (2 * (m + 1)) := by
            rw [pow_mul]
            norm_num
          have h2 : (2 : ℚ) ^ (2 * (m + 1)) = 2 * (2 : ℚ) ^ (2 * m + 1) := by
            rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, pow_succ]
            ring
          have h3 : (2 : ℚ) ^ (2 * (m + 1) + 1) = 4 * (2 : ℚ) ^ (2 * m + 1) := by
            rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, pow_add]
            norm_num
            ring
          rw [show 2 * (m + 1 + 1) = 2 * (m + 1) + 2 by ring]
          rw [h4, h2, h3]
          apply (mul_right_inj' (show (2 : ℚ) ^ (2 * m + 1) ≠ 0 by positivity)).mp
          field_simp
          have cs := choose_two_step (m + 1)
          norm_cast at cs ⊢
          linear_combination -(cs + cs)

end A285388lem

theorem OMA.solution : type_of% @OMA.S_oeis_a285388.main := by
  intro n hn
  unfold OMA.S_oeis_a285388.sumA
  rw [A285388lem.sum_half (n ^ 2)]
  field_simp [show (n : ℚ) ≠ 0 by positivity]
  norm_cast
