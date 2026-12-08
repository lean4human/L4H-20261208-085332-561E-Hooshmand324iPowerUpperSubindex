import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Data.Int.Basic

/-- The set of nonnegative integer bases raised to the fixed power `k`. -/
def hooshmandPowerSet (k : ℕ) : Set ℤ :=
  Set.range fun m : ℕ => (m : ℤ) ^ k

/-- The ordered sum map on `A × B` has unique representations. -/
def hooshmandDirectAdd {G : Type} [Add G] (A B : Set G) : Prop :=
  Function.Injective (fun p : A × B => (p.1 : G) + (p.2 : G))

/-- A right subfactor is an inclusion-maximal set of right summands. -/
def hooshmandRightSubfactor {G : Type} [Add G] (A B : Set G) : Prop :=
  hooshmandDirectAdd A B ∧
    ∀ ⦃C : Set G⦄, B ⊆ C → hooshmandDirectAdd A C → C ⊆ B

/-- The upper subindex is the supremum of the cardinalities of right subfactors. -/
noncomputable def hooshmandUpperSubindex (A : Set ℤ) : Cardinal :=
  sSup {c | ∃ B : Set ℤ, hooshmandRightSubfactor A B ∧ c = Cardinal.mk B}

/-- The proposed calculation for the upper-subindex clause of Problem 3.24(i). -/
def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    hooshmandUpperSubindex (hooshmandPowerSet k) =
      if k = 1 then 1 else if k = 2 then 2 else Cardinal.aleph0
