import Glue
import Block4
import Block68
import Block324
import Block1092

namespace D193
theorem window4 (t : ℕ) (hl : 4 ≤ t) (hu : t < 68) : stopped t := by
  rcases Block4.window_reduction t hl hu with hm | hr
  · exact check_kept Block4.kept ((((LastD193.headExtras).drop 0).take 37)) (by decide +kernel)
      (segment_stop _ LastD193.headExtras_verified 0 37) t hm
  · exact hr

theorem window68 (t : ℕ) (hl : 68 ≤ t) (hu : t < 324) : stopped t := by
  rcases Block68.window_reduction t hl hu with hm | hr
  · exact check_kept Block68.kept ((((LastD193.headExtras).drop 37).take 5)) (by decide +kernel)
      (segment_stop _ LastD193.headExtras_verified 37 5) t hm
  · exact hr

theorem window324 (t : ℕ) (hl : 324 ≤ t) (hu : t < 1092) : stopped t := by
  rcases Block324.window_reduction t hl hu with hm | hr
  · exact check_kept Block324.kept ((((LastD193.headExtras).drop 42).take 5)) (by decide +kernel)
      (segment_stop _ LastD193.headExtras_verified 42 5) t hm
  · exact hr

theorem window1092 (t : ℕ) (hl : 1092 ≤ t) (hu : t < 3334) : stopped t := by
  rcases Block1092.window_reduction t hl hu with hm | hr
  · exact check_kept Block1092.kept ((((LastD193.headExtras).drop 47).take 4)) (by decide +kernel)
      (segment_stop _ LastD193.headExtras_verified 47 4) t hm
  · exact hr

theorem region0 (t : ℕ) (hl : 4 ≤ t) (hu : t < 3334) : stopped t := by
  by_cases h4 : t < 68
  · exact window4 t (by omega) h4
  by_cases h68 : t < 324
  · exact window68 t (by omega) h68
  by_cases h324 : t < 1092
  · exact window324 t (by omega) h324
  exact window1092 t (by omega) hu

end D193
