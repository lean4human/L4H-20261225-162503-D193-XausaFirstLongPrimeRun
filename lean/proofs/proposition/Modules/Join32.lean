import Glue
import Block7863599
import Block8163599
import Block8463599
import Block8763599

namespace D193
theorem window7863599 (t : ℕ) (hl : 7863599 ≤ t) (hu : t < 8163599) : stopped t := by
  rcases Block7863599.window_reduction t hl hu with hm | hr
  · exact check_kept Block7863599.kept ((((List.map Prod.fst (LastD193.chunks[48]'(by decide))).drop 212).take 44) ++ (((List.map Prod.fst (LastD193.chunks[49]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[50]'(by decide))).drop 0).take 181)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 48 (by decide)) 212 44) (segment_stop _ (row_stop 49 (by decide)) 0 256)) (segment_stop _ (row_stop 50 (by decide)) 0 181)) t hm
  · exact hr

theorem window8163599 (t : ℕ) (hl : 8163599 ≤ t) (hu : t < 8463599) : stopped t := by
  rcases Block8163599.window_reduction t hl hu with hm | hr
  · exact check_kept Block8163599.kept ((((List.map Prod.fst (LastD193.chunks[50]'(by decide))).drop 181).take 75) ++ (((List.map Prod.fst (LastD193.chunks[51]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[52]'(by decide))).drop 0).take 156)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 50 (by decide)) 181 75) (segment_stop _ (row_stop 51 (by decide)) 0 256)) (segment_stop _ (row_stop 52 (by decide)) 0 156)) t hm
  · exact hr

theorem window8463599 (t : ℕ) (hl : 8463599 ≤ t) (hu : t < 8763599) : stopped t := by
  rcases Block8463599.window_reduction t hl hu with hm | hr
  · exact check_kept Block8463599.kept ((((List.map Prod.fst (LastD193.chunks[52]'(by decide))).drop 156).take 100) ++ (((List.map Prod.fst (LastD193.chunks[53]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[54]'(by decide))).drop 0).take 125)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 52 (by decide)) 156 100) (segment_stop _ (row_stop 53 (by decide)) 0 256)) (segment_stop _ (row_stop 54 (by decide)) 0 125)) t hm
  · exact hr

theorem window8763599 (t : ℕ) (hl : 8763599 ≤ t) (hu : t < 9063599) : stopped t := by
  rcases Block8763599.window_reduction t hl hu with hm | hr
  · exact check_kept Block8763599.kept ((((List.map Prod.fst (LastD193.chunks[54]'(by decide))).drop 125).take 131) ++ (((List.map Prod.fst (LastD193.chunks[55]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[56]'(by decide))).drop 0).take 57)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 54 (by decide)) 125 131) (segment_stop _ (row_stop 55 (by decide)) 0 256)) (segment_stop _ (row_stop 56 (by decide)) 0 57)) t hm
  · exact hr

theorem region32 (t : ℕ) (hl : 7863599 ≤ t) (hu : t < 9063599) : stopped t := by
  by_cases h7863599 : t < 8163599
  · exact window7863599 t (by omega) h7863599
  by_cases h8163599 : t < 8463599
  · exact window8163599 t (by omega) h8163599
  by_cases h8463599 : t < 8763599
  · exact window8463599 t (by omega) h8463599
  exact window8763599 t (by omega) hu

end D193
