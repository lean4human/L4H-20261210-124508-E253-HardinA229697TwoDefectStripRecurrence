import Mathlib

/-- The only bonds join two consecutive columns. The pairs list the row in
the left column first, then the row in the right column. -/
def Hardin229697.betweenColumns : Finset (Fin 4 × Fin 4) :=
  {(0, 0), (1, 1), (2, 2), (3, 3), (1, 0), (2, 1), (3, 2)}

def Hardin229697.withinColumn : Finset (Fin 4 × Fin 4) := ∅

/-- A bond is a defect exactly when both colours agree. -/
def Hardin229697.bondDefects {q k : ℕ} (bonds : Finset (Fin k × Fin k))
    (r t : Fin k → Fin q) : ℕ :=
  (bonds.filter fun e => r e.1 = t e.2).card

def Hardin229697.tailDefects {q k : ℕ} (withinBonds acrossBonds : Finset (Fin k × Fin k)) :
    (Fin k → Fin q) → List (Fin k → Fin q) → ℕ
  | _, [] => 0
  | r, t :: ts =>
      Hardin229697.bondDefects acrossBonds r t + Hardin229697.bondDefects withinBonds t t +
        Hardin229697.tailDefects withinBonds acrossBonds t ts

def Hardin229697.defects {q k : ℕ} (withinBonds acrossBonds : Finset (Fin k × Fin k)) :
    List (Fin k → Fin q) → ℕ
  | [] => 0
  | r :: rs =>
      Hardin229697.bondDefects withinBonds r r + Hardin229697.tailDefects withinBonds acrossBonds r rs

/-- Each colour smaller than the colour at a cell must have appeared earlier. -/
def Hardin229697.Canonical {C : Type*} [LT C] {k : ℕ} (A : C → Fin k) : Prop :=
  ∀ i b, b < A i → ∃ j, j < i ∧ A j = b

/-- The count uses row-major order for first appearances and a column list for bonds. -/
def Hardin229697.count (n : ℕ) : ℕ :=
  letI : DecidablePred (fun A : Fin 4 × Fin n → Fin 3 =>
    @Hardin229697.Canonical (Fin 4 × Fin n)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A) :=
    fun _ => by
      unfold Hardin229697.Canonical
      infer_instance
  (Finset.univ.filter fun A : Fin 4 × Fin n → Fin 3 =>
    Hardin229697.defects Hardin229697.withinColumn Hardin229697.betweenColumns
        (List.ofFn fun j i => A (i, j)) = 2 ∧
      (@Hardin229697.Canonical (Fin 4 × Fin n)
        (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A)).card

/-- The formula starts at column count 18. The integer signs are literal. -/
def wishpool_target_prop : Prop :=
  ∀ t : ℕ,
    (Hardin229697.count (t + 18) : ℤ) =
      27 * Hardin229697.count (t + 17) - 288 * Hardin229697.count (t + 16) +
      1557 * Hardin229697.count (t + 15) - 4644 * Hardin229697.count (t + 14) +
      8073 * Hardin229697.count (t + 13) - 8343 * Hardin229697.count (t + 12) +
      5022 * Hardin229697.count (t + 11) - 1620 * Hardin229697.count (t + 10) +
      216 * Hardin229697.count (t + 9)
