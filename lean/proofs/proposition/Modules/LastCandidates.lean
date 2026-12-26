import LastPart0
import LastPart1
import LastPart2
import LastPart3
import LastPart4
import LastPart5
import LastPart6
import LastPart7
namespace LastD193

def chunks : List (List (ℕ × ℕ)) := [rows0, rows1, rows2, rows3, rows4, rows5, rows6, rows7, rows8, rows9, rows10, rows11, rows12, rows13, rows14, rows15, rows16, rows17, rows18, rows19, rows20, rows21, rows22, rows23, rows24, rows25, rows26, rows27, rows28, rows29, rows30, rows31, rows32, rows33, rows34, rows35, rows36, rows37, rows38, rows39, rows40, rows41, rows42, rows43, rows44, rows45, rows46, rows47, rows48, rows49, rows50, rows51, rows52, rows53, rows54, rows55, rows56, rows57, rows58, rows59, rows60, rows61, rows62, rows63, rows64, rows65, rows66, rows67, rows68, rows69, rows70, rows71, rows72, rows73, rows74, rows75, rows76, rows77, rows78, rows79, rows80, rows81, rows82, rows83, rows84]
def lastCandidates : List ℕ := chunks.flatMap (List.map Prod.fst)

theorem lastCandidates_verified : ∀ t ∈ lastCandidates, ∃ k ≤ 4, karttunenRun (3*t+1) k := by
  intro t ht
  obtain ⟨l, hl, ht⟩ := List.mem_flatMap.mp ht
  have hAll : chunks.all (fun r => r.all valid) = true := by
    simp only [chunks, List.all_cons, Bool.and_eq_true, List.all_nil, and_true]
    exact ⟨checked0, checked1, checked2, checked3, checked4, checked5, checked6, checked7, checked8, checked9, checked10, checked11, checked12, checked13, checked14, checked15, checked16, checked17, checked18, checked19, checked20, checked21, checked22, checked23, checked24, checked25, checked26, checked27, checked28, checked29, checked30, checked31, checked32, checked33, checked34, checked35, checked36, checked37, checked38, checked39, checked40, checked41, checked42, checked43, checked44, checked45, checked46, checked47, checked48, checked49, checked50, checked51, checked52, checked53, checked54, checked55, checked56, checked57, checked58, checked59, checked60, checked61, checked62, checked63, checked64, checked65, checked66, checked67, checked68, checked69, checked70, checked71, checked72, checked73, checked74, checked75, checked76, checked77, checked78, checked79, checked80, checked81, checked82, checked83, checked84⟩
  exact run_of_list ((List.all_eq_true.mp hAll) l hl) ht

end LastD193
