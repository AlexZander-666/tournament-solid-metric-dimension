import Logs
import Bound
import Count
import Upper

noncomputable section
open Real
namespace Solid

theorem capacity {V : Type} [Fintype V] [Nontrivial V] {T : V → V → Prop}
    {S : Finset V} (ht : Tournament T) (hr : Resolves T S) :
    Fintype.card V ≤ 9 ^ S.card := by
  have hs := resolves_iff.mp hr
  by_cases hx : ∃ x, x ∉ S
  · obtain ⟨x, hx⟩ := hx
    have hk := (bound_of_nontrivial ht hs hx).1
    exact (count ht hs (fun _ h ↦ bound_of_nontrivial ht hs h)).trans
      (capacity_arith _ hk)
  · push Not at hx
    have hu : S = Finset.univ := Finset.eq_univ_of_forall hx
    rw [hu, Finset.card_univ]
    exact (Nat.lt_pow_self (by decide : 1 < 9)).le

theorem original (n : ℕ) (hn : 3 ≤ n) : Target n := by
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_fin]; omega)
  refine ⟨log_lower n (m n) hn ?_, le_min (m_le_order n) ?_, log_upper n hn⟩
  · obtain ⟨T,ht,hT⟩ := m_attained n
    obtain ⟨S,hs,hS⟩ := beta_attained T
    rw [hT, hS]
    simpa using capacity ht hs
  · by_cases h : 2 * ⌈logb 2 n⌉₊ + 3 < n
    · obtain ⟨T, ht, S, hs, he⟩ := upper n _ h (ceil_capacity n hn)
      exact (m_le ht).trans ((beta_le (resolves_iff.mpr hs)).trans he.le)
    · exact (m_le_order n).trans (not_lt.mp h)

def Claim : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    logb 2 n / logb 2 9 ≤ (m n : ℝ) ∧
    m n ≤ min n (2 * ⌈logb 2 n⌉₊ + 3) ∧
    (min n (2 * ⌈logb 2 n⌉₊ + 3) : ℕ) ≤ 4 * logb 2 n

theorem result : Claim := original

def Growth : Prop :=
  ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ n : ℕ, 3 ≤ n →
    c * logb 2 n ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ C * logb 2 n

theorem growth : Growth := by
  have hp : 0 < logb 2 9 := logb_pos (by norm_num) (by norm_num)
  have he : 1 ≤ logb 2 9 := by
    apply (le_logb_iff_rpow_le (by norm_num) (by norm_num)).mpr
    norm_num
  refine ⟨1 / logb 2 9, 4, by positivity, (div_le_iff₀ hp).mpr (by linarith), ?_⟩
  intro n hn
  obtain ⟨hl,hm,hu⟩ := original n hn
  exact ⟨by rw [one_div, inv_mul_eq_div]; exact hl, (Nat.cast_le.mpr hm).trans hu⟩

end Solid
