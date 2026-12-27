import Minima
import Mathlib.Analysis.SpecialFunctions.Log.Base
noncomputable section
open Real
namespace Solid

def Target (n : ℕ) : Prop :=
  logb 2 n / logb 2 9 ≤ (m n : ℝ) ∧
  m n ≤ min n (2 * ⌈logb 2 n⌉₊ + 3) ∧
  (min n (2 * ⌈logb 2 n⌉₊ + 3) : ℕ) ≤ 4 * logb 2 n

theorem log_lower (n k : ℕ) (hn : 3 ≤ n) (h : n ≤ 9^k) :
    logb 2 n / logb 2 9 ≤ (k : ℝ) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (div_le_iff₀ (logb_pos (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) < 9))).mpr
  rw [← logb_pow]
  exact logb_le_logb_of_le (by norm_num) hp (by exact_mod_cast h)

theorem ceil_capacity (n : ℕ) (hn : 3 ≤ n) : n ≤ 2 ^ ⌈logb 2 n⌉₊ := by
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have e := (logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hp).mp (Nat.le_ceil _)
  rw [Real.rpow_natCast] at e
  exact_mod_cast e

theorem log_upper (n : ℕ) (hn : 3 ≤ n) :
    (min n (2 * ⌈logb 2 n⌉₊ + 3) : ℕ) ≤ 4 * logb 2 n := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have hl : 0 < logb 2 n := logb_pos (by norm_num) (by linarith)
  have lemma5 (a : ℕ) (h : (32 : ℝ) ≤ (n : ℝ)^a) : 5 ≤ (a : ℝ) * logb 2 n := by
    rw [← logb_pow]
    apply (le_logb_iff_rpow_le (by norm_num) (pow_pos hp a)).mpr
    convert h using 1
    norm_num
  by_cases hh : 6 ≤ n
  · have h6 : (6 : ℝ) ≤ n := by exact_mod_cast hh
    have l := lemma5 2 (by nlinarith)
    have ce := Nat.ceil_lt_add_one hl.le
    push_cast at l
    apply le_trans (Nat.cast_le.mpr (min_le_right n _))
    push_cast
    linarith
  · have h5 : (n : ℝ) ≤ 5 := by exact_mod_cast (show n ≤ 5 by omega)
    have l := lemma5 4 (by calc
      (32 : ℝ) ≤ 3^4 := by norm_num
      _ ≤ (n : ℝ)^4 := by gcongr)
    push_cast at l
    apply le_trans (Nat.cast_le.mpr (min_le_left n _))
    linarith

end Solid
