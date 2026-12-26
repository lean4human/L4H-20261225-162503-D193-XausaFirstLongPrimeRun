import Glue
import Block1863599
import Block2163599
import Block2463599
import Block2763599

namespace D193
theorem window1863599 (t : ℕ) (hl : 1863599 ≤ t) (hu : t < 2163599) : stopped t := by
  rcases Block1863599.window_reduction t hl hu with hm | hr
  · exact check_kept Block1863599.kept ((((List.map Prod.fst (LastD193.chunks[11]'(by decide))).drop 242).take 14) ++ (((List.map Prod.fst (LastD193.chunks[12]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[13]'(by decide))).drop 0).take 209)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 11 (by decide)) 242 14) (segment_stop _ (row_stop 12 (by decide)) 0 256)) (segment_stop _ (row_stop 13 (by decide)) 0 209)) t hm
  · exact hr

theorem window2163599 (t : ℕ) (hl : 2163599 ≤ t) (hu : t < 2463599) : stopped t := by
  rcases Block2163599.window_reduction t hl hu with hm | hr
  · exact check_kept Block2163599.kept ((((List.map Prod.fst (LastD193.chunks[13]'(by decide))).drop 209).take 47) ++ (((List.map Prod.fst (LastD193.chunks[14]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[15]'(by decide))).drop 0).take 185)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 13 (by decide)) 209 47) (segment_stop _ (row_stop 14 (by decide)) 0 256)) (segment_stop _ (row_stop 15 (by decide)) 0 185)) t hm
  · exact hr

theorem window2463599 (t : ℕ) (hl : 2463599 ≤ t) (hu : t < 2763599) : stopped t := by
  rcases Block2463599.window_reduction t hl hu with hm | hr
  · exact check_kept Block2463599.kept ((((List.map Prod.fst (LastD193.chunks[15]'(by decide))).drop 185).take 71) ++ (((List.map Prod.fst (LastD193.chunks[16]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[17]'(by decide))).drop 0).take 147)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 15 (by decide)) 185 71) (segment_stop _ (row_stop 16 (by decide)) 0 256)) (segment_stop _ (row_stop 17 (by decide)) 0 147)) t hm
  · exact hr

theorem window2763599 (t : ℕ) (hl : 2763599 ≤ t) (hu : t < 3063599) : stopped t := by
  rcases Block2763599.window_reduction t hl hu with hm | hr
  · exact check_kept Block2763599.kept ((((List.map Prod.fst (LastD193.chunks[17]'(by decide))).drop 147).take 109) ++ (((List.map Prod.fst (LastD193.chunks[18]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[19]'(by decide))).drop 0).take 89)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 17 (by decide)) 147 109) (segment_stop _ (row_stop 18 (by decide)) 0 256)) (segment_stop _ (row_stop 19 (by decide)) 0 89)) t hm
  · exact hr

theorem region12 (t : ℕ) (hl : 1863599 ≤ t) (hu : t < 3063599) : stopped t := by
  by_cases h1863599 : t < 2163599
  · exact window1863599 t (by omega) h1863599
  by_cases h2163599 : t < 2463599
  · exact window2163599 t (by omega) h2163599
  by_cases h2463599 : t < 2763599
  · exact window2463599 t (by omega) h2463599
  exact window2763599 t (by omega) hu

end D193
