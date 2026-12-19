-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.StripDefectsTwo.HardinA229697Strip

open D5.S3.Combinatorics.TraceAvoidingArrays
open D5.S3.StatisticalMechanics.Potts.StripDefects
open D5.S3.StatisticalMechanics.Potts.StripDefectsTwo

private theorem hardin229697_defects_eq (columns : List (Fin 4 → Fin 3)) :
    Hardin229697.defects Hardin229697.withinColumn Hardin229697.betweenColumns columns =
      DefectTransfer.defects HardinA229589StripData.horizontal HardinA229589StripData.between
        columns := by
  have targetWithin : Hardin229697.withinColumn = ∅ := rfl
  have upstreamWithin : HardinA229589StripData.horizontal = ∅ := by decide +kernel
  have across : Hardin229697.betweenColumns = HardinA229589StripData.between := by
    decide +kernel
  rw [targetWithin, upstreamWithin, across]
  have bondEq (left right : Fin 4 → Fin 3) :
      Hardin229697.bondDefects HardinA229589StripData.between left right =
        DefectTransfer.bondDefects HardinA229589StripData.between left right := by
    unfold Hardin229697.bondDefects DefectTransfer.bondDefects
    apply congrArg Finset.card
    apply Finset.ext
    intro bond
    simp only [Finset.mem_filter]
  -- With no within-column bonds, the next step counts just the adjacent pair.
  cases columns with
  | nil => simp only [Hardin229697.defects, DefectTransfer.defects]
  | cons left rest =>
    induction rest generalizing left with
    | nil =>
      simp only [Hardin229697.defects, Hardin229697.tailDefects, Hardin229697.bondDefects,
        DefectTransfer.defects, DefectTransfer.tailDefects, DefectTransfer.bondDefects,
        Finset.filter_empty, Finset.card_empty, Nat.add_zero]
    | cons right rest ih =>
      calc
        Hardin229697.defects ∅ HardinA229589StripData.between (left :: right :: rest) =
            Hardin229697.bondDefects HardinA229589StripData.between left right +
              Hardin229697.defects ∅ HardinA229589StripData.between (right :: rest) := by
          simp only [Hardin229697.defects, Hardin229697.tailDefects, Hardin229697.bondDefects,
            Finset.filter_empty, Finset.card_empty, Nat.zero_add, Nat.add_zero]
        _ = DefectTransfer.bondDefects HardinA229589StripData.between left right +
              DefectTransfer.defects ∅ HardinA229589StripData.between (right :: rest) := by
          rw [bondEq, ih right]
        _ = DefectTransfer.defects ∅ HardinA229589StripData.between (left :: right :: rest) := by
          simp only [DefectTransfer.defects, DefectTransfer.tailDefects, DefectTransfer.bondDefects,
            Finset.filter_empty, Finset.card_empty, Nat.zero_add, Nat.add_zero]

private theorem hardin229697_count_eq (n : ℕ) :
    Hardin229697.count n = HardinA229697Strip.a n := by
  unfold Hardin229697.count HardinA229697Strip.a
  -- The two filters carry different decidability instances. `congr` reduces the
  -- equality to the two predicates and closes the instance goal by subsingletons.
  congr 2
  simp only [hardin229697_defects_eq,
    Hardin229697.Canonical, HardinA233177Canonical.Canonical]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro t
  simp only [hardin229697_count_eq]
  exact HardinA229697Strip.result t
