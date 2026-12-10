-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.StripDefectsTwo.HardinA229697Strip

private theorem hardin229697_count_eq (n : ℕ) :
    Hardin229697.count n = D5.S3.StatisticalMechanics.Potts.StripDefectsTwo.HardinA229697Strip.a n := by
  unfold Hardin229697.count D5.S3.StatisticalMechanics.Potts.StripDefectsTwo.HardinA229697Strip.a
  apply congrArg Finset.card
  apply Finset.ext
  intro A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] <;> rfl

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro t
  simp only [hardin229697_count_eq]
  exact D5.S3.StatisticalMechanics.Potts.StripDefectsTwo.HardinA229697Strip.result t
