import Base
noncomputable section
open scoped ENat
namespace Solid
variable {V : Type} [Fintype V]

theorem full (T : V → V → Prop) : Resolves T Finset.univ := by
  apply resolves_iff.mpr
  intro u v huv
  exact ⟨u, Finset.mem_univ _, by rw [d_self]; exact d_pos T huv⟩

theorem beta_attained (T : V → V → Prop) :
    ∃ S : Finset V, Resolves T S ∧ beta T = S.card := by
  unfold beta
  exact Nat.sInf_mem (s := {k | ∃ S : Finset V, Resolves T S ∧ k = S.card}) ⟨_, Finset.univ, full T, rfl⟩

omit [Fintype V] in
theorem beta_le {T : V → V → Prop} {S : Finset V} (h : Resolves T S) :
    beta T ≤ S.card := Nat.sInf_le ⟨S,h,rfl⟩

theorem ordered (n : ℕ) : Tournament (fun a b : Fin n ↦ a < b) := by
  refine ⟨fun _ ↦ lt_irrefl _, fun u v h ↦ ?_⟩
  exact ⟨fun e ↦ not_lt.mpr e.le, fun e ↦ lt_of_le_of_ne (not_lt.mp e) h⟩

theorem m_attained (n : ℕ) :
    ∃ T : Fin n → Fin n → Prop, Tournament T ∧ m n = beta T := by
  unfold m
  exact Nat.sInf_mem (s := {k | ∃ T : Fin n → Fin n → Prop, Tournament T ∧ k = beta T}) ⟨_, _, ordered n, rfl⟩

theorem m_le {n : ℕ} {T : Fin n → Fin n → Prop} (ht : Tournament T) :
    m n ≤ beta T := Nat.sInf_le ⟨T, ht, rfl⟩

theorem m_le_order (n : ℕ) : m n ≤ n := by
  simpa using (m_le (ordered n)).trans (beta_le (full _))

theorem square_bound (k : ℕ) (hk : 3 ≤ k) : 2*k^2 ≤ 3^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 3]
    nlinarith [Nat.mul_le_mul hk hk]

theorem capacity_arith (k : ℕ) (hk : 3 ≤ k) :
    k + (1 + k*(2*k-4))*3^k ≤ 9^k := by
  have hq : 1 ≤ 3^k := Nat.one_le_pow k 3 (by decide)
  have ha : k + (1+k*(2*k-4)) ≤ 2*k^2 := by
    have he : 2*k-4+4 = 2*k := by omega
    nlinarith [congrArg (fun z ↦ k*z) he]
  calc
    _ ≤ (k + (1+k*(2*k-4)))*3^k := by
      rw [add_mul k]
      exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left k hq) _
    _ ≤ 3^k*3^k := Nat.mul_le_mul_right _ (ha.trans (square_bound k hk))
    _ = _ := by rw [← mul_pow]; norm_num

end Solid
