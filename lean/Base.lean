import Defs
noncomputable section
open scoped ENat
namespace Solid
variable {V : Type} {T : V → V → Prop} {x y z : V} {n : ℕ}

theorem d_le (h : Walk T x y n) : d T x y ≤ (n : ℕ∞) :=
  sInf_le ⟨n,h,rfl⟩

@[simp] theorem d_self (T : V → V → Prop) (x : V) : d T x x = 0 := by
  exact le_antisymm (by simpa using d_le (T := T) (x := x) Walk.nil) zero_le

theorem d_walk (h : d T x y ≠ ⊤) : Walk T x y (d T x y).toNat := by
  let A : Set ℕ∞ := {a | ∃ n : ℕ, Walk T x y n ∧ a = (n : ℕ∞)}
  have hn : A.Nonempty := by
    by_contra he
    apply h
    change sInf A = ⊤
    rw [Set.not_nonempty_iff_eq_empty.mp he, sInf_empty]
  obtain ⟨k, hk, he⟩ := csInf_mem hn
  change d T x y = (k : ℕ∞) at he
  simpa [he] using hk

theorem d_pos (T : V → V → Prop) (h : x ≠ y) : 0 < d T x y := by
  by_contra! he
  have hz := le_antisymm he zero_le
  have hw := d_walk (show d T x y ≠ ⊤ by simp [hz])
  rw [hz, ENat.toNat_zero] at hw
  cases hw
  exact h rfl

theorem d_edge (h : T x y) (hne : x ≠ y) : d T x y = 1 := by
  apply le_antisymm
  · simpa using d_le (Walk.step Walk.nil h)
  · exact Order.one_le_iff_ne_zero.mpr (d_pos T hne).ne'

theorem one_lt_d (hne : x ≠ y) (h : ¬ T x y) : 1 < d T x y := by
  by_contra! he
  have ht := le_antisymm he (Order.one_le_iff_ne_zero.mpr (d_pos T hne).ne')
  have hw := d_walk (show d T x y ≠ ⊤ by simp [ht])
  rw [ht, ENat.toNat_one] at hw
  cases hw with
  | step hw' e =>
    cases hw'
    exact h e

theorem Walk.append {m : ℕ} (a : Walk T x y n) (b : Walk T y z m) :
    Walk T x z (n + m) := by
  induction b with
  | nil => exact a
  | step _ e ih => exact .step ih e

theorem d_tri (T : V → V → Prop) (x y z : V) : d T x z ≤ d T x y + d T y z := by
  by_cases a : d T x y = ⊤
  · simp [a]
  by_cases b : d T y z = ⊤
  · simp [b]
  simpa only [Nat.cast_add, ENat.natCast_toNat a, ENat.natCast_toNat b] using
    d_le ((d_walk a).append (d_walk b))

theorem resolves_iff {S : Finset V} : Resolves T S ↔ Strict T S := by
  constructor
  · intro hr u v h
    have hn : ({u,v} : Set V) ≠ {v} := by
      intro e
      have hu : u ∈ ({u,v} : Set V) := by simp
      rw [e] at hu
      exact h hu
    obtain ⟨s,hs,hne⟩ := hr v {u,v} ⟨u, by simp⟩ hn
    refine ⟨s,hs,?_⟩
    by_contra! he
    apply hne
    apply le_antisymm
    · apply le_iInf
      rintro ⟨w,hw⟩
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · exact he
      · have ew : w = v := hw
        exact le_of_eq (congrArg (d T s) ew.symm)
    · exact iInf_le (fun w : ({u,v} : Set V) ↦ d T s w) ⟨v, by simp⟩
  · intro hs v X hX hn
    have hex : ∃ u ∈ X, u ≠ v := by
      by_contra! he
      obtain ⟨w,hw⟩ := hX
      apply hn
      ext a
      simp only [Set.mem_singleton_iff]
      exact ⟨he a, fun ha ↦ (ha.symm ▸ (he w hw ▸ hw : v ∈ X))⟩
    obtain ⟨u,hu,h⟩ := hex
    obtain ⟨s,hm,hl⟩ := hs u v h
    exact ⟨s,hm,(lt_of_le_of_lt (iInf_le (fun w : X ↦ d T s w) ⟨u,hu⟩) hl).ne'⟩

end Solid
