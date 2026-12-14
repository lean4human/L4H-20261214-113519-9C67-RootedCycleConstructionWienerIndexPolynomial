import Mathlib

open SimpleGraph
open scoped Sym2

def soltesGeneratedN (t : ℕ) : ℕ := 18 * t^2

def soltesGeneratedK (t : ℕ) : ℕ := 3 * t^2 - 1

def soltesGeneratedR (t : ℕ) : ℕ := 6 * t^2

noncomputable def doubledWiener {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  ∑ v : V, ∑ w : V, G.dist v w

abbrev BouquetVertex (k n r : ℕ) :=
  Option ((Fin k × Fin (n-1)) ⊕ Fin r)

def bouquetAt {k n r : ℕ} (branch : Fin k) (j : Fin n) : BouquetVertex k n r :=
  if atHub : j.val = 0 then none
  else some (Sum.inl (branch,⟨j.val-1,by have := j.isLt; omega⟩))

def bouquet {k n r : ℕ} : SimpleGraph (BouquetVertex k n r) :=
  SimpleGraph.fromEdgeSet {edge | 
    (∃ (branch : Fin k) (x y : Fin n), (cycleGraph n).Adj x y ∧
      edge = s(bouquetAt branch x,bouquetAt branch y)) ∨
    ∃ j : Fin r, edge = s(none,some (Sum.inr j))}

def originalWiener (t : ℤ) : ℤ :=
  13122*t^10-10206*t^8+2754*t^6-252*t^4+6*t^2

def wishpool_target_prop : Prop :=
  ∀ t : ℕ, 0 < t →
    let n := soltesGeneratedN t
    let k := soltesGeneratedK t
    let r := soltesGeneratedR t
    (doubledWiener (bouquet (k := k) (n := n) (r := r)) : ℤ) = 2 * originalWiener t
