import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

noncomputable section
open scoped ENat
namespace Solid
variable {V : Type}

def Tournament (T : V → V → Prop) : Prop :=
  (∀ v, ¬ T v v) ∧ ∀ u v, u ≠ v → (T u v ↔ ¬ T v u)

inductive Walk (T : V → V → Prop) (x : V) : V → ℕ → Prop where
  | nil : Walk T x x 0
  | step {y z : V} {n : ℕ} : Walk T x y n → T y z → Walk T x z (n+1)

def d (T : V → V → Prop) (x y : V) : ℕ∞ :=
  sInf {a | ∃ n : ℕ, Walk T x y n ∧ a = (n : ℕ∞)}

def dSet (T : V → V → Prop) (s : V) (X : Set V) : ℕ∞ :=
  ⨅ x : X, d T s x

def Resolves (T : V → V → Prop) (S : Finset V) : Prop :=
  ∀ v : V, ∀ X : Set V, X.Nonempty → X ≠ {v} → ∃ s ∈ S, d T s v ≠ dSet T s X

def Strict (T : V → V → Prop) (S : Finset V) : Prop :=
  ∀ u v : V, u ≠ v → ∃ s ∈ S, d T s u < d T s v

def beta (T : V → V → Prop) : ℕ := sInf {k | ∃ S : Finset V, Resolves T S ∧ k = S.card}
def m (n : ℕ) : ℕ := sInf {k | ∃ T : Fin n → Fin n → Prop, Tournament T ∧ k = beta T}

end Solid
