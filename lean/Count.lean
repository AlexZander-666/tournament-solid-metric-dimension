import Base
import Mathlib.Data.Fintype.BigOperators

noncomputable section
open scoped ENat
namespace Solid

variable {V : Type} [Fintype V] {T : V → V → Prop}

def outSet (T : V → V → Prop) (x : V) : Finset V := by
  classical
  exact Finset.univ.filter (T x)

theorem mem_outSet {x y : V} : y ∈ outSet T x ↔ T x y := by
  classical
  simp [outSet]

/-- In nonincreasing full outdegree order, ties work in both directions. -/
theorem degree_two (ht : Tournament T) (x y : V)
    (h : (outSet T y).card ≤ (outSet T x).card) : d T x y ≤ (2 : ℕ∞) := by
  by_cases e : x = y
  · subst y
    simp
  by_contra hn
  have hxy : ¬ T x y := fun a ↦ hn (by rw [d_edge a e]; norm_num)
  have hsub : outSet T x ⊆ outSet T y := by
    intro z hz
    have a := mem_outSet.mp hz
    have ne : y ≠ z := by
      rintro rfl
      exact hxy a
    apply mem_outSet.mpr
    apply (ht.2 y z ne).mpr
    intro b
    apply hn
    simpa using d_le (Walk.step (Walk.step Walk.nil a) b)
  apply (not_lt_of_ge h)
  apply Finset.card_lt_card
  exact (Finset.ssubset_iff_of_subset hsub).mpr
    ⟨x, mem_outSet.mpr ((ht.2 y x (Ne.symm e)).mpr hxy), fun hx ↦ ht.1 x (mem_outSet.mp hx)⟩

/-- Each coordinate is already shifted down by one. A prefix contains all
points whose degree is at least the current degree, including every tie. -/
theorem prefix_count {X I : Type} [Fintype X] [Fintype I] (B : ℕ)
    (deg : X → ℕ) (a : X → I → ℕ)
    (bounded : ∀ x i, a x i ≤ B)
    (step : ∀ x y, deg y ≤ deg x → ∀ i, a y i ≤ a x i + 2)
    (sep : Function.Injective a) :
    Fintype.card X ≤ (1 + Fintype.card I * B) * 3 ^ Fintype.card I := by
  classical
  have mins (x : X) (i : I) :
      ∃ z : X, deg x ≤ deg z ∧ ∀ y, deg x ≤ deg y → a z i ≤ a y i := by
    let P := Finset.univ.filter fun y ↦ deg x ≤ deg y
    have mem (y : X) : y ∈ P ↔ deg x ≤ deg y := by simp [P]
    obtain ⟨z, hz, hm⟩ := P.exists_min_image (fun y ↦ a y i) ⟨x, (mem x).mpr le_rfl⟩
    exact ⟨z, (mem z).mp hz, fun y hy ↦ hm y ((mem y).mpr hy)⟩
  choose z hz hm using mins
  let p (x : X) (i : I) := a (z x i) i
  have lower (x : X) (i : I) : p x i ≤ a x i := hm x i x le_rfl
  have nested (x y : X) (h : deg y ≤ deg x) (i : I) : p y i ≤ p x i :=
    hm y i (z x i) (h.trans (hz x i))
  have upper (x : X) (i : I) : a x i ≤ p x i + 2 := step (z x i) x (hz x i) i
  let segment (x : X) : Fin (1 + Fintype.card I * B) :=
    ⟨∑ i, p x i, by
      have h := Finset.univ.sum_le_card_nsmul (p x) B
        (fun i _ ↦ (lower x i).trans (bounded x i))
      rw [Finset.card_univ, smul_eq_mul] at h
      rw [Nat.add_comm 1]
      exact Nat.lt_succ_of_le h⟩
  let off (x : X) (i : I) : Fin 3 :=
    ⟨a x i - p x i, by have := upper x i; omega⟩
  have same (x y : X) (hd : deg y ≤ deg x) (he : segment y = segment x) :
      p y = p x := by
    have eq : ∑ i, p y i = ∑ i, p x i := congrArg Fin.val he
    funext i
    exact (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ nested x y hd j)).mp eq i
      (Finset.mem_univ i)
  let code (x : X) := (segment x, off x)
  have inj : Function.Injective code := by
    intro x y he
    have hseg : segment x = segment y := congrArg Prod.fst he
    have hoff : off x = off y := congrArg Prod.snd he
    have ep : p x = p y := by
      rcases le_total (deg x) (deg y) with h | h
      · exact same y x h hseg
      · exact (same x y h hseg.symm).symm
    apply sep
    funext i
    have hi : a x i - p x i = a y i - p y i := congrArg Fin.val (congrFun hoff i)
    have hx := lower x i
    have hy := lower y i
    rw [ep] at hx hi
    omega
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] using
    Fintype.card_le_of_injective code inj

theorem count {V : Type} [Fintype V] {T : V → V → Prop} {S : Finset V}
    (ht : Tournament T) (hs : Strict T S)
    (hb : ∀ x : V, x ∉ S → 3 ≤ S.card ∧
      ∀ s ∈ S, d T s x ≤ ((2*S.card-3 : ℕ) : ℕ∞)) :
    Fintype.card V ≤ S.card + (1 + S.card*(2*S.card-4))*3^S.card := by
  classical
  let X := {x : V // x ∉ S}
  let deg (x : X) := (outSet T x.val).card
  -- Positivity and finiteness justify the shift even in a disconnected tournament.
  have coord (x : X) (i : ↥S) :
      ∃ m : ℕ, d T i.val x.val = ((m + 1 : ℕ) : ℕ∞) ∧ m ≤ 2*S.card-4 := by
    have hne : i.val ≠ x.val := fun e ↦ x.property (e ▸ i.property)
    have hp := d_pos T hne
    obtain ⟨hk, hdist⟩ := hb x.val x.property
    have h := hdist i.val i.property
    have fin := (lt_of_le_of_lt h (ENat.natCast_lt_top _)).ne
    have eq := ENat.natCast_toNat fin
    have hn : 0 < (d T i.val x.val).toNat := by
      apply ENat.natCast_lt_natCast.mp
      rw [Nat.cast_zero, eq]
      exact hp
    have hu : (d T i.val x.val).toNat ≤ 2*S.card-3 :=
      ENat.natCast_le_natCast.mp (eq.le.trans h)
    refine ⟨(d T i.val x.val).toNat - 1, ?_, by omega⟩
    rw [Nat.sub_add_cancel hn, eq]
  choose a ha bound using coord
  have step (x y : X) (h : deg y ≤ deg x) (i : ↥S) : a y i ≤ a x i + 2 := by
    have hd := (d_tri T i.val x.val y.val).trans
      (add_le_add_right (degree_two ht x.val y.val h) _)
    rw [ha y i, ha x i] at hd
    have hn : a y i + 1 ≤ a x i + 1 + 2 := by
      apply ENat.natCast_le_natCast.mp
      simpa only [Nat.cast_add, Nat.cast_ofNat] using hd
    omega
  have sep : Function.Injective a := by
    intro x y he
    apply Subtype.ext
    by_contra hne
    obtain ⟨s, hmem, hlt⟩ := hs x.val y.val hne
    exact hlt.ne ((ha x ⟨s, hmem⟩).trans (by rw [he, ← ha y ⟨s, hmem⟩]))
  have hc := prefix_count (2*S.card-4) deg a bound step sep
  have hx : Fintype.card X = Fintype.card V - S.card := by
    simpa only [Fintype.card_coe] using Fintype.card_subtype_compl (fun v ↦ v ∈ S)
  rw [hx, Fintype.card_coe] at hc
  omega

end Solid
