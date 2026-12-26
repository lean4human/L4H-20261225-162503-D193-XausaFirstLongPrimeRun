import Glue
import Block12663599
import Block12963599
import Block13263599
import Block13563599

namespace D193
theorem window12663599 (t : ℕ) (hl : 12663599 ≤ t) (hu : t < 12963599) : stopped t := by
  rcases Block12663599.window_reduction t hl hu with hm | hr
  · exact check_kept Block12663599.kept ((((List.map Prod.fst (LastD193.chunks[78]'(by decide))).drop 126).take 130) ++ (((List.map Prod.fst (LastD193.chunks[79]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[80]'(by decide))).drop 0).take 108)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 78 (by decide)) 126 130) (segment_stop _ (row_stop 79 (by decide)) 0 256)) (segment_stop _ (row_stop 80 (by decide)) 0 108)) t hm
  · exact hr

theorem window12963599 (t : ℕ) (hl : 12963599 ≤ t) (hu : t < 13263599) : stopped t := by
  rcases Block12963599.window_reduction t hl hu with hm | hr
  · exact check_kept Block12963599.kept ((((List.map Prod.fst (LastD193.chunks[80]'(by decide))).drop 108).take 148) ++ (((List.map Prod.fst (LastD193.chunks[81]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[82]'(by decide))).drop 0).take 110)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 80 (by decide)) 108 148) (segment_stop _ (row_stop 81 (by decide)) 0 256)) (segment_stop _ (row_stop 82 (by decide)) 0 110)) t hm
  · exact hr

theorem window13263599 (t : ℕ) (hl : 13263599 ≤ t) (hu : t < 13563599) : stopped t := by
  rcases Block13263599.window_reduction t hl hu with hm | hr
  · exact check_kept Block13263599.kept ((((List.map Prod.fst (LastD193.chunks[82]'(by decide))).drop 110).take 146) ++ (((List.map Prod.fst (LastD193.chunks[83]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[84]'(by decide))).drop 0).take 66)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 82 (by decide)) 110 146) (segment_stop _ (row_stop 83 (by decide)) 0 256)) (segment_stop _ (row_stop 84 (by decide)) 0 66)) t hm
  · exact hr

theorem window13563599 (t : ℕ) (hl : 13563599 ≤ t) (hu : t < 13680482) : stopped t := by
  rcases Block13563599.window_reduction t hl hu with hm | hr
  · exact check_kept Block13563599.kept ((((List.map Prod.fst (LastD193.chunks[84]'(by decide))).drop 66).take 183)) (by decide +kernel)
      (segment_stop _ (row_stop 84 (by decide)) 66 183) t hm
  · exact hr

theorem region48 (t : ℕ) (hl : 12663599 ≤ t) (hu : t < 13680482) : stopped t := by
  by_cases h12663599 : t < 12963599
  · exact window12663599 t (by omega) h12663599
  by_cases h12963599 : t < 13263599
  · exact window12963599 t (by omega) h12963599
  by_cases h13263599 : t < 13563599
  · exact window13263599 t (by omega) h13263599
  exact window13563599 t (by omega) hu

end D193
