import Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Prod.Lex
import Mathlib.Order.PiLex

noncomputable section
open scoped ENat
namespace Solid

namespace Upper

variable {A B : Type} {r m : ℕ}

-- The left-to-right predicate fixes both orientations of every cross pair.
def join (P : A → A → Prop) (Q : B → B → Prop) (C : A → B → Prop) :
    A ⊕ B → A ⊕ B → Prop
  | .inl a, .inl b => P a b
  | .inr a, .inr b => Q a b
  | .inl a, .inr b => C a b
  | .inr b, .inl a => ¬ C a b

theorem join_tournament {P : A → A → Prop} {Q : B → B → Prop}
    (hp : Tournament P) (hq : Tournament Q) (C : A → B → Prop) :
    Tournament (join P Q C) := by
  constructor
  · rintro (a | b)
    · exact hp.1 a
    · exact hq.1 b
  · rintro (a | b) (a' | b') h
    · exact hp.2 a a' (fun e => h (congrArg Sum.inl e))
    · exact not_not.symm
    · exact Iff.rfl
    · exact hq.2 b b' (fun e => h (congrArg Sum.inr e))

theorem ordered [LinearOrder B] (f : A → B) (hf : Function.Injective f) :
    Tournament (fun x y => f x < f y) := by
  refine ⟨fun x => lt_irrefl _, fun x y h => ?_⟩
  exact ⟨fun hxy => not_lt_of_ge hxy.le, fun hyx => lt_of_le_of_ne (le_of_not_gt hyx) (hf.ne h)⟩

abbrev Mark (r : ℕ) := Fin 3 ⊕ (Fin r × Fin 2)
abbrev Word (r : ℕ) := Fin r → Fin 2

def cycle (a b : Fin 3) : Prop := b = a + 1

theorem cycle_tournament : Tournament cycle := by
  unfold Tournament cycle
  decide

def inside (r : ℕ) : Mark r → Mark r → Prop :=
  join cycle (fun p q => toLex p < toLex q) (fun _ _ => False)

def selected (w : Fin m ↪ Word r) : Mark r → Fin m → Prop
  | .inl _, _ => True
  | .inr p, x => p.2 = w x p.1

def arc (w : Fin m ↪ Word r) : Mark r ⊕ Fin m → Mark r ⊕ Fin m → Prop :=
  join (inside r) (fun x y => toLex (w x) < toLex (w y)) (selected w)

theorem arc_tournament (w : Fin m ↪ Word r) : Tournament (arc w) := by
  have hi : Tournament (inside r) :=
    join_tournament cycle_tournament (ordered toLex toLex.injective) _
  exact join_tournament hi (ordered (fun x => toLex (w x)) (toLex.injective.comp w.injective)) _

-- For an outside first vertex, find one outgoing landmark arc and
-- rule out both equality and an arc to the second vertex.
theorem witness (w : Fin m ↪ Word r) (x : Fin m) (v : Mark r ⊕ Fin m)
    (h : Sum.inr x ≠ v) :
    ∃ s : Mark r, Sum.inl s ≠ v ∧ arc w (.inl s) (.inr x) ∧ ¬ arc w (.inl s) v := by
  rcases v with (g | p) | y
  · have hn : g ≠ g + 1 := by
      intro he
      exact cycle_tournament.1 g he
    refine ⟨.inl (g + 1), ?_, trivial, ?_⟩
    · exact fun he => hn (Sum.inl.inj (Sum.inl.inj he)).symm
    · exact (cycle_tournament.2 g (g + 1) hn).mp rfl
  · exact ⟨.inl 0, by simp, trivial, id⟩
  · have hxy : x ≠ y := fun e => h (congrArg Sum.inr e)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (w.injective.ne hxy)
    exact ⟨.inr (i, w x i), by simp, rfl, hi⟩

theorem card_mark (r : ℕ) : Fintype.card (Mark r) = 2*r+3 := by
  simp only [Mark, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

-- Only adjacency is transported. All distance comparisons are made on Fin n.
theorem realize {n : ℕ} (w : Fin m ↪ Word r) (e : (Mark r ⊕ Fin m) ≃ Fin n) :
    ∃ T : Fin n → Fin n → Prop, Tournament T ∧
      ∃ S : Finset (Fin n), Strict T S ∧ S.card = 2*r+3 := by
  let T := fun u v => arc w (e.symm u) (e.symm v)
  let f := fun s : Mark r => e (.inl s)
  have hf : Function.Injective f := e.injective.comp Sum.inl_injective
  have hm (s : Mark r) : f s ∈ Finset.univ.image f :=
    Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩
  have ha (s : Mark r) (v : Mark r ⊕ Fin m) : T (f s) (e v) ↔ arc w (.inl s) v := by
    simp only [T, f, Equiv.symm_apply_apply]
  have ht := arc_tournament w
  refine ⟨T, ⟨fun u => ht.1 _, fun u v h => ht.2 _ _ (e.symm.injective.ne h)⟩,
    Finset.univ.image f, ?_, ?_⟩
  · intro u v
    obtain ⟨a, rfl⟩ := e.surjective u
    obtain ⟨b, rfl⟩ := e.surjective v
    intro h
    rcases a with s | x
    · refine ⟨f s, hm s, ?_⟩
      change d T (f s) (f s) < d T (f s) (e b)
      rw [d_self]
      exact d_pos T h
    · obtain ⟨s, hsb, hsx, hno⟩ := witness w x b (fun he => h (congrArg e he))
      refine ⟨f s, hm s, ?_⟩
      have hne : f s ≠ e (.inr x) := e.injective.ne (by simp)
      rw [d_edge ((ha s _).mpr hsx) hne]
      exact one_lt_d (e.injective.ne hsb) (fun he => hno ((ha s b).mp he))
  · rw [Finset.card_image_of_injective _ hf, Finset.card_univ, card_mark]

end Upper

open Upper in
theorem upper (n r : ℕ) (hs : 2*r+3 < n) (hc : n ≤ 2^r) :
    ∃ T : Fin n → Fin n → Prop, Tournament T ∧
      ∃ S : Finset (Fin n), Strict T S ∧ S.card = 2*r+3 := by
  let m := n - (2*r+3)
  have hcap : Fintype.card (Fin m) ≤ Fintype.card (Word r) := by
    simp only [Word, Fintype.card_fun, Fintype.card_fin]
    exact le_trans (Nat.sub_le _ _) hc
  obtain ⟨w⟩ := Function.Embedding.nonempty_of_card_le hcap
  have hsize : Fintype.card (Mark r ⊕ Fin m) = n := by
    rw [Fintype.card_sum, card_mark, Fintype.card_fin]
    exact Nat.add_sub_of_le hs.le
  exact realize w (Fintype.equivFinOfCardEq hsize)

end Solid
