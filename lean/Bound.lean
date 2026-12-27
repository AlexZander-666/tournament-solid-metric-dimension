import Base

noncomputable section
open scoped ENat
namespace Solid

-- The unrestricted signature fails on one vertex.
theorem bound_singleton_counterexample : ∃ (T : Fin 1 → Fin 1 → Prop) (S : Finset (Fin 1)) (x : Fin 1),
    Tournament T ∧ Strict T S ∧ x ∉ S ∧
    ¬ (3 ≤ S.card ∧ ∀ s ∈ S, d T s x ≤ ((2*S.card-3 : ℕ) : ℕ∞)) := by
  refine ⟨fun _ _ => False, ∅, 0, ⟨fun _ => id, ?_⟩, ?_, by simp, by simp⟩
  · exact fun u v h => (h (Subsingleton.elim u v)).elim
  · exact fun u v h => (h (Subsingleton.elim u v)).elim

variable {V : Type} {T : V → V → Prop} {S : Finset V} {a b : V}

-- Reachability in T[S] via predicates closed under a step to another landmark.
def ReachesIn (T : V → V → Prop) (S : Finset V) (a b : V) : Prop :=
  ∀ P : V → Prop, P a → (∀ u, P u → ∀ v ∈ S, T u v → P v) → P b

-- Choose a vertex of the terminal strong component by adding one landmark at a time.
theorem common_target (ht : Tournament T) (hne : S.Nonempty) :
    ∃ c ∈ S, ∀ s ∈ S, ReachesIn T S s c := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hne
  | @insert a S ha ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨c, hc, hreach⟩ := ih hS
      have old : ∀ s ∈ S, ReachesIn T (insert a S) s c := by
        intro s hs P hp hstep
        exact hreach s hs P hp fun u hu v hv => hstep u hu v (Finset.mem_insert_of_mem hv)
      have hne' : a ≠ c := fun he => ha (he.symm ▸ hc)
      by_cases hac : T a c
      · refine ⟨c, Finset.mem_insert_of_mem hc, ?_⟩
        intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hs
        · exact fun _ hp hstep => hstep _ hp c (Finset.mem_insert_of_mem hc) hac
        · exact old s hs
      · have hca := (ht.2 c a hne'.symm).mpr hac
        refine ⟨a, Finset.mem_insert_self .., ?_⟩
        intro s hs P hp hstep
        rcases Finset.mem_insert.mp hs with rfl | hs
        · exact hp
        · exact hstep c (old s hs P hp hstep) a (Finset.mem_insert_self ..) hca
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      refine ⟨a, by simp, ?_⟩
      intro s hs
      have : s = a := by simpa using hs
      subst s
      exact fun _ hp _ => hp

-- Retain distinct visited vertices. A repeated vertex already has its bound,
-- and a fresh vertex costs at most one more step in the full tournament.
theorem reaches_bound (ht : Tournament T) (ha : a ∈ S) (h : ReachesIn T S a b) :
    d T a b ≤ ((S.card - 1 : ℕ) : ℕ∞) := by
  classical
  let P := fun v => ∃ A : Finset V, A ⊆ S ∧ v ∈ A ∧
    ∀ w ∈ A, d T a w ≤ ((A.card - 1 : ℕ) : ℕ∞)
  have start : P a := by
    refine ⟨{a}, by simpa, by simp, ?_⟩
    simp
  have step : ∀ u, P u → ∀ v ∈ S, T u v → P v := by
    rintro u ⟨A, hAS, hu, hA⟩ v hv huv
    by_cases hmem : v ∈ A
    · exact ⟨A, hAS, hmem, hA⟩
    refine ⟨insert v A, Finset.insert_subset hv hAS, Finset.mem_insert_self .., ?_⟩
    intro w hw
    rw [Finset.card_insert_of_notMem hmem, Nat.add_sub_cancel]
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have hpos := Finset.card_pos.mpr (show A.Nonempty from ⟨u, hu⟩)
      have hne : u ≠ w := fun he => ht.1 w (he ▸ huv)
      calc
        d T a w ≤ d T a u + d T u w := d_tri T a u w
        _ ≤ ((A.card - 1 : ℕ) : ℕ∞) + 1 := add_le_add (hA u hu) (d_edge huv hne).le
        _ = (A.card : ℕ∞) := by
          rw [← Nat.cast_add_one, Nat.sub_add_cancel hpos]
    · exact (hA w hw).trans (ENat.natCast_le_natCast.mpr (Nat.sub_le ..))
  obtain ⟨A, hAS, hb, hA⟩ := h P start step
  exact (hA b hb).trans (ENat.natCast_le_natCast.mpr (Nat.sub_le_sub_right
    (Finset.card_le_card hAS) 1))

theorem bound_of_nonempty (ht : Tournament T) (hs : Strict T S) {x : V} (hx : x ∉ S)
    (hS : S.Nonempty) :
    3 ≤ S.card ∧ ∀ s ∈ S, d T s x ≤ ((2*S.card-3 : ℕ) : ℕ∞) := by
  obtain ⟨c, hc, reach⟩ := common_target ht hS
  obtain ⟨t, htm, htx⟩ := hs x c (fun he => hx (he.symm ▸ hc))
  have hpos : 1 ≤ d T t x := Order.one_le_iff_ne_zero.mpr
    (d_pos T (show t ≠ x from fun he => hx (he ▸ htm))).ne'
  have htc : 1 < d T t c := hpos.trans_lt htx
  have hne : t ≠ c := by
    rintro rfl
    simp at htc
  have hct : T c t := (ht.2 c t hne.symm).mpr fun e =>
    htc.ne (d_edge e hne).symm
  have hlt := htx.trans_le (reaches_bound ht htm (reach t htm))
  have hfin := (hlt.trans (ENat.natCast_lt_top _)).ne
  rw [← ENat.natCast_toNat hfin] at hlt hpos
  have hlt' := ENat.natCast_lt_natCast.mp hlt
  have hpos' : 1 ≤ (d T t x).toNat := ENat.natCast_le_natCast.mp (by simpa using hpos)
  refine ⟨by omega, ?_⟩
  intro s hsm
  have hst : ReachesIn T S s t := fun P hp step =>
    step c (reach s hsm P hp step) t htm hct
  calc
    d T s x ≤ d T s t + d T t x := d_tri T s t x
    _ ≤ ((S.card - 1 : ℕ) : ℕ∞) + d T t x := add_le_add (reaches_bound ht hsm hst) le_rfl
    _ ≤ ((2*S.card-3 : ℕ) : ℕ∞) := by
      rw [← ENat.natCast_toNat hfin, ← Nat.cast_add]
      exact ENat.natCast_le_natCast.mpr (by omega)

theorem bound_of_nontrivial {V : Type} [Nontrivial V] {T : V → V → Prop} {S : Finset V}
    (ht : Tournament T) (hs : Strict T S) {x : V} (hx : x ∉ S) :
    3 ≤ S.card ∧ ∀ s ∈ S, d T s x ≤ ((2*S.card-3 : ℕ) : ℕ∞) := by
  obtain ⟨y, hy⟩ := exists_ne x
  obtain ⟨s, hsm, _⟩ := hs y x hy
  exact bound_of_nonempty ht hs hx ⟨s, hsm⟩

-- Exact scope of the missing hypothesis in the unrestricted signature.
theorem bound_failure_iff {V : Type} [Fintype V] {T : V → V → Prop} {S : Finset V}
    (ht : Tournament T) (hs : Strict T S) {x : V} (hx : x ∉ S) :
    ¬ (3 ≤ S.card ∧ ∀ s ∈ S, d T s x ≤ ((2*S.card-3 : ℕ) : ℕ∞)) ↔
    Fintype.card V = 1 ∧ S = ∅ := by
  constructor
  · intro h
    have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp
      (fun hn => h (bound_of_nonempty ht hs hx hn))
    refine ⟨Fintype.card_eq_one_iff.mpr ⟨x, ?_⟩, he⟩
    intro y
    by_contra hy
    obtain ⟨s, hm, _⟩ := hs y x hy
    simp [he] at hm
  · rintro ⟨_, rfl⟩
    simp

end Solid
