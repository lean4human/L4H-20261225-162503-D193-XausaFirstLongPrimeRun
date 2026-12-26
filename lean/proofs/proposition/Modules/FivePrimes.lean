import FiveCriterion
import Mathlib.Tactic.NormNum.Prime
namespace FiveD193
theorem p2 : Nat.Prime 2 := by norm_num
theorem p3 : Nat.Prime 3 := by norm_num
theorem p1789 : Nat.Prime 1789 := by norm_num
theorem p2549 : Nat.Prime 2549 := by norm_num
theorem p5 : Nat.Prime 5 := by norm_num
theorem p11 : Nat.Prime 11 := by norm_num
theorem p2591 : Nat.Prime 2591 := by norm_num
theorem p6840241 : Nat.Prime 6840241 := by
  apply partial_lucas 6840241 6840240 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 6840240 = 2^4 * 3^1 * 5^1 * 11^1 * 2591^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨13, 6840240, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 6840241 13 23 _ (by decide),
        show power 6840241 13 23 (6840241-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 6840241 13 23 _ (by decide),
        show power 6840241 13 23 ((6840241-1)/2) = 6840240 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p3 h
    subst q
    refine ⟨2, 1061817, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 6840241 2 23 _ (by decide),
        show power 6840241 2 23 (6840241-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 6840241 2 23 _ (by decide),
        show power 6840241 2 23 ((6840241-1)/3) = 1061817 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p5 h
    subst q
    refine ⟨2, 2654665, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 6840241 2 23 _ (by decide),
        show power 6840241 2 23 (6840241-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 6840241 2 23 _ (by decide),
        show power 6840241 2 23 ((6840241-1)/5) = 2654665 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p11 h
    subst q
    refine ⟨2, 5668095, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 6840241 2 23 _ (by decide),
        show power 6840241 2 23 (6840241-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 6840241 2 23 _ (by decide),
        show power 6840241 2 23 ((6840241-1)/11) = 5668095 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2591 h
    subst q
    refine ⟨2, 2517397, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 6840241 2 23 _ (by decide),
        show power 6840241 2 23 (6840241-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 6840241 2 23 _ (by decide),
        show power 6840241 2 23 ((6840241-1)/2591) = 2517397 by decide +kernel]
theorem p561466804298419 : Nat.Prime 561466804298419 := by
  apply partial_lucas 561466804298419 561466804298418 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 561466804298418 = 2^1 * 3^2 * 1789^1 * 2549^1 * 6840241^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨2, 561466804298418, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 561466804298419 2 49 _ (by decide),
        show power 561466804298419 2 49 (561466804298419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 561466804298419 2 49 _ (by decide),
        show power 561466804298419 2 49 ((561466804298419-1)/2) = 561466804298418 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p3 h
    subst q
    refine ⟨2, 41041447, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 561466804298419 2 49 _ (by decide),
        show power 561466804298419 2 49 (561466804298419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 561466804298419 2 49 _ (by decide),
        show power 561466804298419 2 49 ((561466804298419-1)/3) = 41041447 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1789 h
    subst q
    refine ⟨2, 467206003436226, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 561466804298419 2 49 _ (by decide),
        show power 561466804298419 2 49 (561466804298419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 561466804298419 2 49 _ (by decide),
        show power 561466804298419 2 49 ((561466804298419-1)/1789) = 467206003436226 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2549 h
    subst q
    refine ⟨2, 225174262805509, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 561466804298419 2 49 _ (by decide),
        show power 561466804298419 2 49 (561466804298419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 561466804298419 2 49 _ (by decide),
        show power 561466804298419 2 49 ((561466804298419-1)/2549) = 225174262805509 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p6840241 h
    subst q
    refine ⟨2, 510179231635570, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 561466804298419 2 49 _ (by decide),
        show power 561466804298419 2 49 (561466804298419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 561466804298419 2 49 _ (by decide),
        show power 561466804298419 2 49 ((561466804298419-1)/6840241) = 510179231635570 by decide +kernel]
theorem p7 : Nat.Prime 7 := by norm_num
theorem p19 : Nat.Prime 19 := by norm_num
theorem p2917 : Nat.Prime 2917 := by norm_num
theorem p17 : Nat.Prime 17 := by norm_num
theorem p79 : Nat.Prime 79 := by norm_num
theorem p131 : Nat.Prime 131 := by norm_num
theorem p457 : Nat.Prime 457 := by norm_num
theorem p482408287 : Nat.Prime 482408287 := by
  apply partial_lucas 482408287 482408286 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 482408286 = 2^1 * 3^1 * 17^1 * 79^1 * 131^1 * 457^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h | h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨3, 482408286, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 482408287 3 29 _ (by decide),
        show power 482408287 3 29 (482408287-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 482408287 3 29 _ (by decide),
        show power 482408287 3 29 ((482408287-1)/2) = 482408286 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p3 h
    subst q
    refine ⟨5, 13680482, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 482408287 5 29 _ (by decide),
        show power 482408287 5 29 (482408287-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 482408287 5 29 _ (by decide),
        show power 482408287 5 29 ((482408287-1)/3) = 13680482 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p17 h
    subst q
    refine ⟨2, 426975698, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 482408287 2 29 _ (by decide),
        show power 482408287 2 29 (482408287-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 482408287 2 29 _ (by decide),
        show power 482408287 2 29 ((482408287-1)/17) = 426975698 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p79 h
    subst q
    refine ⟨2, 298267096, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 482408287 2 29 _ (by decide),
        show power 482408287 2 29 (482408287-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 482408287 2 29 _ (by decide),
        show power 482408287 2 29 ((482408287-1)/79) = 298267096 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p131 h
    subst q
    refine ⟨2, 404736409, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 482408287 2 29 _ (by decide),
        show power 482408287 2 29 (482408287-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 482408287 2 29 _ (by decide),
        show power 482408287 2 29 ((482408287-1)/131) = 404736409 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p457 h
    subst q
    refine ⟨2, 436940972, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 482408287 2 29 _ (by decide),
        show power 482408287 2 29 (482408287-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 482408287 2 29 _ (by decide),
        show power 482408287 2 29 ((482408287-1)/457) = 436940972 by decide +kernel]
theorem p105081657443026567307203399327 : Nat.Prime 105081657443026567307203399327 := by
  apply partial_lucas 105081657443026567307203399327 105081657443026567307203399326 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 105081657443026567307203399326 = 2^1 * 3^2 * 7^1 * 19^1 * 1789^1 * 2549^1 * 2917^1 * 6840241^1 * 482408287^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h | h | h | h | h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨3, 105081657443026567307203399326, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 105081657443026567307203399327 3 97 _ (by decide),
        show power 105081657443026567307203399327 3 97 (105081657443026567307203399327-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 105081657443026567307203399327 3 97 _ (by decide),
        show power 105081657443026567307203399327 3 97 ((105081657443026567307203399327-1)/2) = 105081657443026567307203399326 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p3 h
    subst q
    refine ⟨3, 561466804298419, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 105081657443026567307203399327 3 97 _ (by decide),
        show power 105081657443026567307203399327 3 97 (105081657443026567307203399327-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 105081657443026567307203399327 3 97 _ (by decide),
        show power 105081657443026567307203399327 3 97 ((105081657443026567307203399327-1)/3) = 561466804298419 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p7 h
    subst q
    refine ⟨2, 938232904465028759655100239, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 105081657443026567307203399327 2 97 _ (by decide),
        show power 105081657443026567307203399327 2 97 (105081657443026567307203399327-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 105081657443026567307203399327 2 97 _ (by decide),
        show power 105081657443026567307203399327 2 97 ((105081657443026567307203399327-1)/7) = 938232904465028759655100239 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p19 h
    subst q
    refine ⟨2, 39264051024077033856538041394, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 105081657443026567307203399327 2 97 _ (by decide),
        show power 105081657443026567307203399327 2 97 (105081657443026567307203399327-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 105081657443026567307203399327 2 97 _ (by decide),
        show power 105081657443026567307203399327 2 97 ((105081657443026567307203399327-1)/19) = 39264051024077033856538041394 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1789 h
    subst q
    refine ⟨2, 57938047678612194926264302789, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 105081657443026567307203399327 2 97 _ (by decide),
        show power 105081657443026567307203399327 2 97 (105081657443026567307203399327-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 105081657443026567307203399327 2 97 _ (by decide),
        show power 105081657443026567307203399327 2 97 ((105081657443026567307203399327-1)/1789) = 57938047678612194926264302789 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2549 h
    subst q
    refine ⟨2, 103266492512434159616842466352, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 105081657443026567307203399327 2 97 _ (by decide),
        show power 105081657443026567307203399327 2 97 (105081657443026567307203399327-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 105081657443026567307203399327 2 97 _ (by decide),
        show power 105081657443026567307203399327 2 97 ((105081657443026567307203399327-1)/2549) = 103266492512434159616842466352 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2917 h
    subst q
    refine ⟨2, 103234838285399555100676122735, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 105081657443026567307203399327 2 97 _ (by decide),
        show power 105081657443026567307203399327 2 97 (105081657443026567307203399327-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 105081657443026567307203399327 2 97 _ (by decide),
        show power 105081657443026567307203399327 2 97 ((105081657443026567307203399327-1)/2917) = 103234838285399555100676122735 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p6840241 h
    subst q
    refine ⟨2, 81786441246600449989531842339, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 105081657443026567307203399327 2 97 _ (by decide),
        show power 105081657443026567307203399327 2 97 (105081657443026567307203399327-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 105081657443026567307203399327 2 97 _ (by decide),
        show power 105081657443026567307203399327 2 97 ((105081657443026567307203399327-1)/6840241) = 81786441246600449989531842339 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p482408287 h
    subst q
    refine ⟨2, 83758895766681171806021988173, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 105081657443026567307203399327 2 97 _ (by decide),
        show power 105081657443026567307203399327 2 97 (105081657443026567307203399327-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 105081657443026567307203399327 2 97 _ (by decide),
        show power 105081657443026567307203399327 2 97 ((105081657443026567307203399327-1)/482408287) = 83758895766681171806021988173 by decide +kernel]
theorem p2411 : Nat.Prime 2411 := by norm_num
theorem p16708231 : Nat.Prime 16708231 := by
  apply partial_lucas 16708231 16708230 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 16708230 = 2^1 * 3^2 * 5^1 * 7^1 * 11^1 * 2411^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h | h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨3, 16708230, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 16708231 3 24 _ (by decide),
        show power 16708231 3 24 (16708231-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 16708231 3 24 _ (by decide),
        show power 16708231 3 24 ((16708231-1)/2) = 16708230 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p3 h
    subst q
    refine ⟨2, 10707055, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 16708231 2 24 _ (by decide),
        show power 16708231 2 24 (16708231-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 16708231 2 24 _ (by decide),
        show power 16708231 2 24 ((16708231-1)/3) = 10707055 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p5 h
    subst q
    refine ⟨2, 4199887, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 16708231 2 24 _ (by decide),
        show power 16708231 2 24 (16708231-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 16708231 2 24 _ (by decide),
        show power 16708231 2 24 ((16708231-1)/5) = 4199887 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p7 h
    subst q
    refine ⟨2, 10846991, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 16708231 2 24 _ (by decide),
        show power 16708231 2 24 (16708231-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 16708231 2 24 _ (by decide),
        show power 16708231 2 24 ((16708231-1)/7) = 10846991 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p11 h
    subst q
    refine ⟨2, 10911004, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 16708231 2 24 _ (by decide),
        show power 16708231 2 24 (16708231-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 16708231 2 24 _ (by decide),
        show power 16708231 2 24 ((16708231-1)/11) = 10911004 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2411 h
    subst q
    refine ⟨2, 4574636, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 16708231 2 24 _ (by decide),
        show power 16708231 2 24 (16708231-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 16708231 2 24 _ (by decide),
        show power 16708231 2 24 ((16708231-1)/2411) = 4574636 by decide +kernel]
theorem p277 : Nat.Prime 277 := by norm_num
theorem p3181 : Nat.Prime 3181 := by norm_num
theorem p2953 : Nat.Prime 2953 := by norm_num
theorem p35437 : Nat.Prime 35437 := by
  apply partial_lucas 35437 35436 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 35436 = 2^2 * 3^1 * 2953^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨2, 35436, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 35437 2 16 _ (by decide),
        show power 35437 2 16 (35437-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 35437 2 16 _ (by decide),
        show power 35437 2 16 ((35437-1)/2) = 35436 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p3 h
    subst q
    refine ⟨3, 1910, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 35437 3 16 _ (by decide),
        show power 35437 3 16 (35437-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 35437 3 16 _ (by decide),
        show power 35437 3 16 ((35437-1)/3) = 1910 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2953 h
    subst q
    refine ⟨2, 4096, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 35437 2 16 _ (by decide),
        show power 35437 2 16 (35437-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 35437 2 16 _ (by decide),
        show power 35437 2 16 ((35437-1)/2953) = 4096 by decide +kernel]
theorem p67 : Nat.Prime 67 := by norm_num
theorem p53 : Nat.Prime 53 := by norm_num
theorem p521 : Nat.Prime 521 := by norm_num
theorem p18757 : Nat.Prime 18757 := by
  apply partial_lucas 18757 18756 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 18756 = 2^2 * 3^2 * 521^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨2, 18756, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 18757 2 15 _ (by decide),
        show power 18757 2 15 (18757-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 18757 2 15 _ (by decide),
        show power 18757 2 15 ((18757-1)/2) = 18756 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p3 h
    subst q
    refine ⟨2, 14673, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 18757 2 15 _ (by decide),
        show power 18757 2 15 (18757-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 18757 2 15 _ (by decide),
        show power 18757 2 15 ((18757-1)/3) = 14673 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p521 h
    subst q
    refine ⟨2, 18546, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 18757 2 15 _ (by decide),
        show power 18757 2 15 (18757-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 18757 2 15 _ (by decide),
        show power 18757 2 15 ((18757-1)/521) = 18546 by decide +kernel]
theorem p1988243 : Nat.Prime 1988243 := by
  apply partial_lucas 1988243 1988242 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1988242 = 2^1 * 53^1 * 18757^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨2, 1988242, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 1988243 2 21 _ (by decide),
        show power 1988243 2 21 (1988243-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 1988243 2 21 _ (by decide),
        show power 1988243 2 21 ((1988243-1)/2) = 1988242 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p53 h
    subst q
    refine ⟨2, 246588, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 1988243 2 21 _ (by decide),
        show power 1988243 2 21 (1988243-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 1988243 2 21 _ (by decide),
        show power 1988243 2 21 ((1988243-1)/53) = 246588 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p18757 h
    subst q
    refine ⟨2, 78823, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 1988243 2 21 _ (by decide),
        show power 1988243 2 21 (1988243-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 1988243 2 21 _ (by decide),
        show power 1988243 2 21 ((1988243-1)/18757) = 78823 by decide +kernel]
theorem p799273687 : Nat.Prime 799273687 := by
  apply partial_lucas 799273687 799273686 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 799273686 = 2^1 * 3^1 * 67^1 * 1988243^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨3, 799273686, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 799273687 3 30 _ (by decide),
        show power 799273687 3 30 (799273687-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 799273687 3 30 _ (by decide),
        show power 799273687 3 30 ((799273687-1)/2) = 799273686 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p3 h
    subst q
    refine ⟨3, 34037567, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 799273687 3 30 _ (by decide),
        show power 799273687 3 30 (799273687-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 799273687 3 30 _ (by decide),
        show power 799273687 3 30 ((799273687-1)/3) = 34037567 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p67 h
    subst q
    refine ⟨2, 642731715, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 799273687 2 30 _ (by decide),
        show power 799273687 2 30 (799273687-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 799273687 2 30 _ (by decide),
        show power 799273687 2 30 ((799273687-1)/67) = 642731715 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1988243 h
    subst q
    refine ⟨2, 550292271, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 799273687 2 30 _ (by decide),
        show power 799273687 2 30 (799273687-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 799273687 2 30 _ (by decide),
        show power 799273687 2 30 ((799273687-1)/1988243) = 550292271 by decide +kernel]
theorem p2096405008266615564253 : Nat.Prime 2096405008266615564253 := by
  apply partial_lucas 2096405008266615564253 2096405008266615564252 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 2096405008266615564252 = 2^2 * 3^1 * 7^1 * 277^1 * 3181^1 * 35437^1 * 799273687^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h | h | h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨2, 2096405008266615564252, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 2096405008266615564253 2 71 _ (by decide),
        show power 2096405008266615564253 2 71 (2096405008266615564253-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 2096405008266615564253 2 71 _ (by decide),
        show power 2096405008266615564253 2 71 ((2096405008266615564253-1)/2) = 2096405008266615564252 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p3 h
    subst q
    refine ⟨2, 187155601432806, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 2096405008266615564253 2 71 _ (by decide),
        show power 2096405008266615564253 2 71 (2096405008266615564253-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 2096405008266615564253 2 71 _ (by decide),
        show power 2096405008266615564253 2 71 ((2096405008266615564253-1)/3) = 187155601432806 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p7 h
    subst q
    refine ⟨2, 74619867461008811510, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 2096405008266615564253 2 71 _ (by decide),
        show power 2096405008266615564253 2 71 (2096405008266615564253-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 2096405008266615564253 2 71 _ (by decide),
        show power 2096405008266615564253 2 71 ((2096405008266615564253-1)/7) = 74619867461008811510 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p277 h
    subst q
    refine ⟨2, 885376784749504321429, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 2096405008266615564253 2 71 _ (by decide),
        show power 2096405008266615564253 2 71 (2096405008266615564253-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 2096405008266615564253 2 71 _ (by decide),
        show power 2096405008266615564253 2 71 ((2096405008266615564253-1)/277) = 885376784749504321429 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p3181 h
    subst q
    refine ⟨2, 1676061642884460073612, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 2096405008266615564253 2 71 _ (by decide),
        show power 2096405008266615564253 2 71 (2096405008266615564253-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 2096405008266615564253 2 71 _ (by decide),
        show power 2096405008266615564253 2 71 ((2096405008266615564253-1)/3181) = 1676061642884460073612 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p35437 h
    subst q
    refine ⟨2, 1824090457375579506068, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 2096405008266615564253 2 71 _ (by decide),
        show power 2096405008266615564253 2 71 (2096405008266615564253-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 2096405008266615564253 2 71 _ (by decide),
        show power 2096405008266615564253 2 71 ((2096405008266615564253-1)/35437) = 1824090457375579506068 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p799273687 h
    subst q
    refine ⟨2, 345539871564235695016, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 2096405008266615564253 2 71 _ (by decide),
        show power 2096405008266615564253 2 71 (2096405008266615564253-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 2096405008266615564253 2 71 _ (by decide),
        show power 2096405008266615564253 2 71 ((2096405008266615564253-1)/799273687) = 345539871564235695016 by decide +kernel]
theorem p3680718243657860257199487271578931726319598647790475817419 : Nat.Prime 3680718243657860257199487271578931726319598647790475817419 := by
  apply partial_lucas 3680718243657860257199487271578931726319598647790475817419 3680718243657860257199487271578931726319598647790475817418 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 3680718243657860257199487271578931726319598647790475817418 = 2^1 * 3^2 * 7^1 * 19^1 * 1789^1 * 2549^1 * 2917^1 * 16708231^1 * 6840241^1 * 482408287^1 * 2096405008266615564253^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h | h | h | h | h | h | h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨2, 3680718243657860257199487271578931726319598647790475817418, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 3680718243657860257199487271578931726319598647790475817419 2 192 _ (by decide),
        show power 3680718243657860257199487271578931726319598647790475817419 2 192 (3680718243657860257199487271578931726319598647790475817419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 3680718243657860257199487271578931726319598647790475817419 2 192 _ (by decide),
        show power 3680718243657860257199487271578931726319598647790475817419 2 192 ((3680718243657860257199487271578931726319598647790475817419-1)/2) = 3680718243657860257199487271578931726319598647790475817418 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p3 h
    subst q
    refine ⟨3, 105081657443026567307203399327, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 3680718243657860257199487271578931726319598647790475817419 3 192 _ (by decide),
        show power 3680718243657860257199487271578931726319598647790475817419 3 192 (3680718243657860257199487271578931726319598647790475817419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 3680718243657860257199487271578931726319598647790475817419 3 192 _ (by decide),
        show power 3680718243657860257199487271578931726319598647790475817419 3 192 ((3680718243657860257199487271578931726319598647790475817419-1)/3) = 105081657443026567307203399327 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p7 h
    subst q
    refine ⟨2, 1688131041118882168651206483687695158259443882275255474732, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 3680718243657860257199487271578931726319598647790475817419 2 192 _ (by decide),
        show power 3680718243657860257199487271578931726319598647790475817419 2 192 (3680718243657860257199487271578931726319598647790475817419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 3680718243657860257199487271578931726319598647790475817419 2 192 _ (by decide),
        show power 3680718243657860257199487271578931726319598647790475817419 2 192 ((3680718243657860257199487271578931726319598647790475817419-1)/7) = 1688131041118882168651206483687695158259443882275255474732 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p19 h
    subst q
    refine ⟨2, 465801020540500422078547551691302541467598878206721698073, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 3680718243657860257199487271578931726319598647790475817419 2 192 _ (by decide),
        show power 3680718243657860257199487271578931726319598647790475817419 2 192 (3680718243657860257199487271578931726319598647790475817419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 3680718243657860257199487271578931726319598647790475817419 2 192 _ (by decide),
        show power 3680718243657860257199487271578931726319598647790475817419 2 192 ((3680718243657860257199487271578931726319598647790475817419-1)/19) = 465801020540500422078547551691302541467598878206721698073 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1789 h
    subst q
    refine ⟨2, 3198989047603598330192236959871687931256788647824235924535, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 3680718243657860257199487271578931726319598647790475817419 2 192 _ (by decide),
        show power 3680718243657860257199487271578931726319598647790475817419 2 192 (3680718243657860257199487271578931726319598647790475817419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 3680718243657860257199487271578931726319598647790475817419 2 192 _ (by decide),
        show power 3680718243657860257199487271578931726319598647790475817419 2 192 ((3680718243657860257199487271578931726319598647790475817419-1)/1789) = 3198989047603598330192236959871687931256788647824235924535 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2549 h
    subst q
    refine ⟨2, 1017251403686134960198796463193790948208216212370398934513, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 3680718243657860257199487271578931726319598647790475817419 2 192 _ (by decide),
        show power 3680718243657860257199487271578931726319598647790475817419 2 192 (3680718243657860257199487271578931726319598647790475817419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 3680718243657860257199487271578931726319598647790475817419 2 192 _ (by decide),
        show power 3680718243657860257199487271578931726319598647790475817419 2 192 ((3680718243657860257199487271578931726319598647790475817419-1)/2549) = 1017251403686134960198796463193790948208216212370398934513 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2917 h
    subst q
    refine ⟨2, 3148189078654640336114744350323751604972568709574938440750, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 3680718243657860257199487271578931726319598647790475817419 2 192 _ (by decide),
        show power 3680718243657860257199487271578931726319598647790475817419 2 192 (3680718243657860257199487271578931726319598647790475817419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 3680718243657860257199487271578931726319598647790475817419 2 192 _ (by decide),
        show power 3680718243657860257199487271578931726319598647790475817419 2 192 ((3680718243657860257199487271578931726319598647790475817419-1)/2917) = 3148189078654640336114744350323751604972568709574938440750 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p16708231 h
    subst q
    refine ⟨2, 1489358867264645949914517406986653439629376701576853104152, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 3680718243657860257199487271578931726319598647790475817419 2 192 _ (by decide),
        show power 3680718243657860257199487271578931726319598647790475817419 2 192 (3680718243657860257199487271578931726319598647790475817419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 3680718243657860257199487271578931726319598647790475817419 2 192 _ (by decide),
        show power 3680718243657860257199487271578931726319598647790475817419 2 192 ((3680718243657860257199487271578931726319598647790475817419-1)/16708231) = 1489358867264645949914517406986653439629376701576853104152 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p6840241 h
    subst q
    refine ⟨2, 79194402049321527174049866940917418804149116297856281056, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 3680718243657860257199487271578931726319598647790475817419 2 192 _ (by decide),
        show power 3680718243657860257199487271578931726319598647790475817419 2 192 (3680718243657860257199487271578931726319598647790475817419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 3680718243657860257199487271578931726319598647790475817419 2 192 _ (by decide),
        show power 3680718243657860257199487271578931726319598647790475817419 2 192 ((3680718243657860257199487271578931726319598647790475817419-1)/6840241) = 79194402049321527174049866940917418804149116297856281056 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p482408287 h
    subst q
    refine ⟨2, 2344130016755459145789474291081352439085372262534939351018, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 3680718243657860257199487271578931726319598647790475817419 2 192 _ (by decide),
        show power 3680718243657860257199487271578931726319598647790475817419 2 192 (3680718243657860257199487271578931726319598647790475817419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 3680718243657860257199487271578931726319598647790475817419 2 192 _ (by decide),
        show power 3680718243657860257199487271578931726319598647790475817419 2 192 ((3680718243657860257199487271578931726319598647790475817419-1)/482408287) = 2344130016755459145789474291081352439085372262534939351018 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2096405008266615564253 h
    subst q
    refine ⟨2, 2689636648874446389699947945242471441144021362120868708754, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 3680718243657860257199487271578931726319598647790475817419 2 192 _ (by decide),
        show power 3680718243657860257199487271578931726319598647790475817419 2 192 (3680718243657860257199487271578931726319598647790475817419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 3680718243657860257199487271578931726319598647790475817419 2 192 _ (by decide),
        show power 3680718243657860257199487271578931726319598647790475817419 2 192 ((3680718243657860257199487271578931726319598647790475817419-1)/2096405008266615564253) = 2689636648874446389699947945242471441144021362120868708754 by decide +kernel]
theorem p13 : Nat.Prime 13 := by norm_num
theorem p181 : Nat.Prime 181 := by norm_num
theorem p8017 : Nat.Prime 8017 := by norm_num
theorem p3413 : Nat.Prime 3413 := by norm_num
theorem p20479 : Nat.Prime 20479 := by
  apply partial_lucas 20479 20478 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 20478 = 2^1 * 3^1 * 3413^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨3, 20478, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 20479 3 15 _ (by decide),
        show power 20479 3 15 (20479-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 20479 3 15 _ (by decide),
        show power 20479 3 15 ((20479-1)/2) = 20478 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p3 h
    subst q
    refine ⟨2, 7412, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 20479 2 15 _ (by decide),
        show power 20479 2 15 (20479-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 20479 2 15 _ (by decide),
        show power 20479 2 15 ((20479-1)/3) = 7412 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p3413 h
    subst q
    refine ⟨2, 64, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 20479 2 15 _ (by decide),
        show power 20479 2 15 (20479-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 20479 2 15 _ (by decide),
        show power 20479 2 15 ((20479-1)/3413) = 64 by decide +kernel]
theorem p193 : Nat.Prime 193 := by norm_num
theorem p3877 : Nat.Prime 3877 := by norm_num
theorem p7482611 : Nat.Prime 7482611 := by
  apply partial_lucas 7482611 7482610 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 7482610 = 2^1 * 5^1 * 193^1 * 3877^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨2, 7482610, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 7482611 2 23 _ (by decide),
        show power 7482611 2 23 (7482611-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 7482611 2 23 _ (by decide),
        show power 7482611 2 23 ((7482611-1)/2) = 7482610 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p5 h
    subst q
    refine ⟨3, 3186324, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 7482611 3 23 _ (by decide),
        show power 7482611 3 23 (7482611-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 7482611 3 23 _ (by decide),
        show power 7482611 3 23 ((7482611-1)/5) = 3186324 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p193 h
    subst q
    refine ⟨2, 5309339, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 7482611 2 23 _ (by decide),
        show power 7482611 2 23 (7482611-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 7482611 2 23 _ (by decide),
        show power 7482611 2 23 ((7482611-1)/193) = 5309339 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p3877 h
    subst q
    refine ⟨2, 4810913, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 7482611 2 23 _ (by decide),
        show power 7482611 2 23 (7482611-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 7482611 2 23 _ (by decide),
        show power 7482611 2 23 ((7482611-1)/3877) = 4810913 by decide +kernel]
theorem p2918218291 : Nat.Prime 2918218291 := by
  apply partial_lucas 2918218291 2918218290 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 2918218290 = 2^1 * 3^1 * 5^1 * 13^1 * 7482611^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨2, 2918218290, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 2918218291 2 32 _ (by decide),
        show power 2918218291 2 32 (2918218291-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 2918218291 2 32 _ (by decide),
        show power 2918218291 2 32 ((2918218291-1)/2) = 2918218290 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p3 h
    subst q
    refine ⟨2, 585049064, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 2918218291 2 32 _ (by decide),
        show power 2918218291 2 32 (2918218291-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 2918218291 2 32 _ (by decide),
        show power 2918218291 2 32 ((2918218291-1)/3) = 585049064 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p5 h
    subst q
    refine ⟨2, 172668860, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 2918218291 2 32 _ (by decide),
        show power 2918218291 2 32 (2918218291-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 2918218291 2 32 _ (by decide),
        show power 2918218291 2 32 ((2918218291-1)/5) = 172668860 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p13 h
    subst q
    refine ⟨2, 676805583, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 2918218291 2 32 _ (by decide),
        show power 2918218291 2 32 (2918218291-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 2918218291 2 32 _ (by decide),
        show power 2918218291 2 32 ((2918218291-1)/13) = 676805583 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p7482611 h
    subst q
    refine ⟨2, 1166050685, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 2918218291 2 32 _ (by decide),
        show power 2918218291 2 32 (2918218291-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 2918218291 2 32 _ (by decide),
        show power 2918218291 2 32 ((2918218291-1)/7482611) = 1166050685 by decide +kernel]
theorem p103 : Nat.Prime 103 := by norm_num
theorem p677 : Nat.Prime 677 := by norm_num
theorem p31 : Nat.Prime 31 := by norm_num
theorem p1069 : Nat.Prime 1069 := by norm_num
theorem p25657 : Nat.Prime 25657 := by
  apply partial_lucas 25657 25656 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 25656 = 2^3 * 3^1 * 1069^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨5, 25656, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 25657 5 15 _ (by decide),
        show power 25657 5 15 (25657-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 25657 5 15 _ (by decide),
        show power 25657 5 15 ((25657-1)/2) = 25656 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p3 h
    subst q
    refine ⟨3, 13592, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 25657 3 15 _ (by decide),
        show power 25657 3 15 (25657-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 25657 3 15 _ (by decide),
        show power 25657 3 15 ((25657-1)/3) = 13592 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1069 h
    subst q
    refine ⟨2, 23195, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 25657 2 15 _ (by decide),
        show power 25657 2 15 (25657-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 25657 2 15 _ (by decide),
        show power 25657 2 15 ((25657-1)/1069) = 23195 by decide +kernel]
theorem p47722021 : Nat.Prime 47722021 := by
  apply partial_lucas 47722021 47722020 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 47722020 = 2^2 * 3^1 * 5^1 * 31^1 * 25657^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨2, 47722020, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 47722021 2 26 _ (by decide),
        show power 47722021 2 26 (47722021-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 47722021 2 26 _ (by decide),
        show power 47722021 2 26 ((47722021-1)/2) = 47722020 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p3 h
    subst q
    refine ⟨3, 13105261, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 47722021 3 26 _ (by decide),
        show power 47722021 3 26 (47722021-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 47722021 3 26 _ (by decide),
        show power 47722021 3 26 ((47722021-1)/3) = 13105261 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p5 h
    subst q
    refine ⟨2, 22771643, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 47722021 2 26 _ (by decide),
        show power 47722021 2 26 (47722021-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 47722021 2 26 _ (by decide),
        show power 47722021 2 26 ((47722021-1)/5) = 22771643 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p31 h
    subst q
    refine ⟨2, 41427759, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 47722021 2 26 _ (by decide),
        show power 47722021 2 26 (47722021-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 47722021 2 26 _ (by decide),
        show power 47722021 2 26 ((47722021-1)/31) = 41427759 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p25657 h
    subst q
    refine ⟨2, 16690215, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 47722021 2 26 _ (by decide),
        show power 47722021 2 26 (47722021-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 47722021 2 26 _ (by decide),
        show power 47722021 2 26 ((47722021-1)/25657) = 16690215 by decide +kernel]
theorem p269 : Nat.Prime 269 := by norm_num
theorem p433 : Nat.Prime 433 := by norm_num
theorem p11184820403 : Nat.Prime 11184820403 := by
  apply partial_lucas 11184820403 11184820402 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 11184820402 = 2^1 * 7^1 * 19^3 * 269^1 * 433^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨2, 11184820402, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 11184820403 2 34 _ (by decide),
        show power 11184820403 2 34 (11184820403-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 11184820403 2 34 _ (by decide),
        show power 11184820403 2 34 ((11184820403-1)/2) = 11184820402 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p7 h
    subst q
    refine ⟨2, 7640020154, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 11184820403 2 34 _ (by decide),
        show power 11184820403 2 34 (11184820403-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 11184820403 2 34 _ (by decide),
        show power 11184820403 2 34 ((11184820403-1)/7) = 7640020154 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p19 h
    subst q
    refine ⟨2, 4821398546, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 11184820403 2 34 _ (by decide),
        show power 11184820403 2 34 (11184820403-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 11184820403 2 34 _ (by decide),
        show power 11184820403 2 34 ((11184820403-1)/19) = 4821398546 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p269 h
    subst q
    refine ⟨2, 8475919815, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 11184820403 2 34 _ (by decide),
        show power 11184820403 2 34 (11184820403-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 11184820403 2 34 _ (by decide),
        show power 11184820403 2 34 ((11184820403-1)/269) = 8475919815 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p433 h
    subst q
    refine ⟨2, 9136821563, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 11184820403 2 34 _ (by decide),
        show power 11184820403 2 34 (11184820403-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 11184820403 2 34 _ (by decide),
        show power 11184820403 2 34 ((11184820403-1)/433) = 9136821563 by decide +kernel]
theorem p2243 : Nat.Prime 2243 := by norm_num
theorem p2417 : Nat.Prime 2417 := by norm_num
theorem p4013 : Nat.Prime 4013 := by norm_num
theorem p224729 : Nat.Prime 224729 := by
  apply partial_lucas 224729 224728 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 224728 = 2^3 * 7^1 * 4013^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨3, 224728, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 224729 3 18 _ (by decide),
        show power 224729 3 18 (224729-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 224729 3 18 _ (by decide),
        show power 224729 3 18 ((224729-1)/2) = 224728 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p7 h
    subst q
    refine ⟨3, 194054, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 224729 3 18 _ (by decide),
        show power 224729 3 18 (224729-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 224729 3 18 _ (by decide),
        show power 224729 3 18 ((224729-1)/7) = 194054 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p4013 h
    subst q
    refine ⟨2, 50987, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 224729 2 18 _ (by decide),
        show power 224729 2 18 (224729-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 224729 2 18 _ (by decide),
        show power 224729 2 18 ((224729-1)/4013) = 50987 by decide +kernel]
theorem p449459 : Nat.Prime 449459 := by
  apply partial_lucas 449459 449458 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 449458 = 2^1 * 224729^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨2, 449458, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 449459 2 19 _ (by decide),
        show power 449459 2 19 (449459-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 449459 2 19 _ (by decide),
        show power 449459 2 19 ((449459-1)/2) = 449458 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p224729 h
    subst q
    refine ⟨2, 4, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 449459 2 19 _ (by decide),
        show power 449459 2 19 (449459-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 449459 2 19 _ (by decide),
        show power 449459 2 19 ((449459-1)/224729) = 4 by decide +kernel]
theorem p4873332019859 : Nat.Prime 4873332019859 := by
  apply partial_lucas 4873332019859 4873332019858 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 4873332019858 = 2^1 * 2243^1 * 2417^1 * 449459^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨2, 4873332019858, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 4873332019859 2 43 _ (by decide),
        show power 4873332019859 2 43 (4873332019859-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 4873332019859 2 43 _ (by decide),
        show power 4873332019859 2 43 ((4873332019859-1)/2) = 4873332019858 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2243 h
    subst q
    refine ⟨2, 1581231407445, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 4873332019859 2 43 _ (by decide),
        show power 4873332019859 2 43 (4873332019859-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 4873332019859 2 43 _ (by decide),
        show power 4873332019859 2 43 ((4873332019859-1)/2243) = 1581231407445 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2417 h
    subst q
    refine ⟨2, 754748715459, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 4873332019859 2 43 _ (by decide),
        show power 4873332019859 2 43 (4873332019859-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 4873332019859 2 43 _ (by decide),
        show power 4873332019859 2 43 ((4873332019859-1)/2417) = 754748715459 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p449459 h
    subst q
    refine ⟨2, 3162755474840, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 4873332019859 2 43 _ (by decide),
        show power 4873332019859 2 43 (4873332019859-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 4873332019859 2 43 _ (by decide),
        show power 4873332019859 2 43 ((4873332019859-1)/449459) = 3162755474840 by decide +kernel]
theorem p1088305908662982621605272299288222763 : Nat.Prime 1088305908662982621605272299288222763 := by
  apply partial_lucas 1088305908662982621605272299288222763 1088305908662982621605272299288222762 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1088305908662982621605272299288222762 = 2^1 * 3^1 * 103^1 * 677^1 * 47722021^1 * 11184820403^1 * 4873332019859^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h | h | h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨2, 1088305908662982621605272299288222762, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 1088305908662982621605272299288222763 2 120 _ (by decide),
        show power 1088305908662982621605272299288222763 2 120 (1088305908662982621605272299288222763-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 1088305908662982621605272299288222763 2 120 _ (by decide),
        show power 1088305908662982621605272299288222763 2 120 ((1088305908662982621605272299288222763-1)/2) = 1088305908662982621605272299288222762 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p3 h
    subst q
    refine ⟨2, 1088305873635763473929749863553756320, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 1088305908662982621605272299288222763 2 120 _ (by decide),
        show power 1088305908662982621605272299288222763 2 120 (1088305908662982621605272299288222763-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 1088305908662982621605272299288222763 2 120 _ (by decide),
        show power 1088305908662982621605272299288222763 2 120 ((1088305908662982621605272299288222763-1)/3) = 1088305873635763473929749863553756320 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p103 h
    subst q
    refine ⟨2, 785079813137503372476265984618017343, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 1088305908662982621605272299288222763 2 120 _ (by decide),
        show power 1088305908662982621605272299288222763 2 120 (1088305908662982621605272299288222763-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 1088305908662982621605272299288222763 2 120 _ (by decide),
        show power 1088305908662982621605272299288222763 2 120 ((1088305908662982621605272299288222763-1)/103) = 785079813137503372476265984618017343 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p677 h
    subst q
    refine ⟨2, 43590900486418734332841508006324088, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 1088305908662982621605272299288222763 2 120 _ (by decide),
        show power 1088305908662982621605272299288222763 2 120 (1088305908662982621605272299288222763-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 1088305908662982621605272299288222763 2 120 _ (by decide),
        show power 1088305908662982621605272299288222763 2 120 ((1088305908662982621605272299288222763-1)/677) = 43590900486418734332841508006324088 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p47722021 h
    subst q
    refine ⟨2, 83656809114810808370402306890463965, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 1088305908662982621605272299288222763 2 120 _ (by decide),
        show power 1088305908662982621605272299288222763 2 120 (1088305908662982621605272299288222763-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 1088305908662982621605272299288222763 2 120 _ (by decide),
        show power 1088305908662982621605272299288222763 2 120 ((1088305908662982621605272299288222763-1)/47722021) = 83656809114810808370402306890463965 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p11184820403 h
    subst q
    refine ⟨2, 615521644284563441450356207072095277, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 1088305908662982621605272299288222763 2 120 _ (by decide),
        show power 1088305908662982621605272299288222763 2 120 (1088305908662982621605272299288222763-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 1088305908662982621605272299288222763 2 120 _ (by decide),
        show power 1088305908662982621605272299288222763 2 120 ((1088305908662982621605272299288222763-1)/11184820403) = 615521644284563441450356207072095277 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p4873332019859 h
    subst q
    refine ⟨2, 369181471643729186784320560560429156, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 1088305908662982621605272299288222763 2 120 _ (by decide),
        show power 1088305908662982621605272299288222763 2 120 (1088305908662982621605272299288222763-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 1088305908662982621605272299288222763 2 120 _ (by decide),
        show power 1088305908662982621605272299288222763 2 120 ((1088305908662982621605272299288222763-1)/4873332019859) = 369181471643729186784320560560429156 by decide +kernel]
theorem p4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 : Nat.Prime 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 := by
  apply partial_lucas 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546326 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546326 = 2^1 * 3^2 * 7^1 * 13^1 * 19^1 * 181^1 * 1789^1 * 2549^1 * 2917^1 * 8017^1 * 20479^1 * 6840241^1 * 482408287^1 * 2918218291^1 * 16708231^1 * 2096405008266615564253^1 * 1088305908662982621605272299288222763^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨3, 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546326, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 3 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 3 381 (4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 3 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 3 381 ((4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1)/2) = 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546326 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p3 h
    subst q
    refine ⟨3, 3680718243657860257199487271578931726319598647790475817419, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 3 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 3 381 (4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 3 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 3 381 ((4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1)/3) = 3680718243657860257199487271578931726319598647790475817419 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p7 h
    subst q
    refine ⟨2, 3030607612773780481589214711351016048641465335049290408938194615114253644192301835768957613904702124377864713710635, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 (4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 ((4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1)/7) = 3030607612773780481589214711351016048641465335049290408938194615114253644192301835768957613904702124377864713710635 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p13 h
    subst q
    refine ⟨2, 3508580155913592476561112269968903124089329963952199326236625554541394651850040708302462723414714692587636150380947, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 (4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 ((4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1)/13) = 3508580155913592476561112269968903124089329963952199326236625554541394651850040708302462723414714692587636150380947 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p19 h
    subst q
    refine ⟨2, 4453850314938270367055716033798126758571645603567533749645019024209000885830428528976795423313966047449409709840746, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 (4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 ((4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1)/19) = 4453850314938270367055716033798126758571645603567533749645019024209000885830428528976795423313966047449409709840746 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p181 h
    subst q
    refine ⟨2, 1835246751320127066667657211954880647833833370211122399579492065466247691840831946751805999167091962069770477220265, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 (4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 ((4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1)/181) = 1835246751320127066667657211954880647833833370211122399579492065466247691840831946751805999167091962069770477220265 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1789 h
    subst q
    refine ⟨2, 1385714202161753485621659755409872962679770402112541776326093448714768137368036273767312419257579469930109197831321, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 (4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 ((4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1)/1789) = 1385714202161753485621659755409872962679770402112541776326093448714768137368036273767312419257579469930109197831321 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2549 h
    subst q
    refine ⟨2, 381208507217673251258680136020834201345726117053151843949670248452892765970161327471741063752431305220051849456318, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 (4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 ((4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1)/2549) = 381208507217673251258680136020834201345726117053151843949670248452892765970161327471741063752431305220051849456318 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2917 h
    subst q
    refine ⟨2, 2607294366087473254894047556144721404597382059537038711808084738710134079404267862749591505066178124258456801328236, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 (4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 ((4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1)/2917) = 2607294366087473254894047556144721404597382059537038711808084738710134079404267862749591505066178124258456801328236 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p8017 h
    subst q
    refine ⟨2, 2389137570741678598462833937840186873523598916361410707360747716728026321702327065063423502991268065633621248324779, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 (4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 ((4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1)/8017) = 2389137570741678598462833937840186873523598916361410707360747716728026321702327065063423502991268065633621248324779 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p20479 h
    subst q
    refine ⟨2, 3871107499646978808754970559328065287828003890132872524835376201329948886334821139030588047501354571390585470489803, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 (4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 ((4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1)/20479) = 3871107499646978808754970559328065287828003890132872524835376201329948886334821139030588047501354571390585470489803 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p6840241 h
    subst q
    refine ⟨2, 3265664292319565625549798267867229721272341552780559758304881626023085044953262681857473035685505062513115444584990, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 (4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 ((4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1)/6840241) = 3265664292319565625549798267867229721272341552780559758304881626023085044953262681857473035685505062513115444584990 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p482408287 h
    subst q
    refine ⟨2, 2407549719501626140285543016480830179473441808678824628409716567047088469210637298980721685894253450490660917739858, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 (4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 ((4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1)/482408287) = 2407549719501626140285543016480830179473441808678824628409716567047088469210637298980721685894253450490660917739858 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2918218291 h
    subst q
    refine ⟨2, 3648850816766657368532979388531166531270927836405859333002428193874052076011160342629151890521385280722620032774908, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 (4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 ((4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1)/2918218291) = 3648850816766657368532979388531166531270927836405859333002428193874052076011160342629151890521385280722620032774908 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p16708231 h
    subst q
    refine ⟨2, 774780493428972930490553753359791866078593094770161605796462272314647483558495233657577449333785748049246983605365, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 (4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 ((4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1)/16708231) = 774780493428972930490553753359791866078593094770161605796462272314647483558495233657577449333785748049246983605365 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2096405008266615564253 h
    subst q
    refine ⟨2, 3000705484133568711134156873186894278783813618479952389809285446313867992183144659936047623163149598228624550274386, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 (4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 ((4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1)/2096405008266615564253) = 3000705484133568711134156873186894278783813618479952389809285446313867992183144659936047623163149598228624550274386 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1088305908662982621605272299288222763 h
    subst q
    refine ⟨2, 480011343956658238497511412414210176950696974879022155940355678053687727910237245691005784124594072383399046233828, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 (4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 _ (by decide),
        show power 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 2 381 ((4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327-1)/1088305908662982621605272299288222763) = 480011343956658238497511412414210176950696974879022155940355678053687727910237245691005784124594072383399046233828 by decide +kernel]
theorem p6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 : Nat.Prime 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 := by
  apply partial_lucas 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546326 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546326 = 2^1 * 3^2 * 7^1 * 13^1 * 19^1 * 181^1 * 1789^1 * 2549^1 * 2917^1 * 8017^1 * 20479^1 * 6840241^1 * 482408287^1 * 2918218291^1 * 16708231^1 * 2096405008266615564253^1 * 1088305908662982621605272299288222763^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨2, 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912418, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 (6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 ((6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1)/2) = 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912418 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p3 h
    subst q
    refine ⟨3, 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 3 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 3 761 (6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 3 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 3 761 ((6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1)/3) = 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p7 h
    subst q
    refine ⟨2, 3218819820446591370671130135087852958476704400639321122701123057599276336926308917050137091031882656721663873728898481871069831364370429942514002077143743210300191650027147396201086133961785590956704078929157625401284035725336008, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 (6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 ((6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1)/7) = 3218819820446591370671130135087852958476704400639321122701123057599276336926308917050137091031882656721663873728898481871069831364370429942514002077143743210300191650027147396201086133961785590956704078929157625401284035725336008 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p13 h
    subst q
    refine ⟨3, 2766088470212702385276755694507222179983184414029284962878286017768106552904436202705732096210921400774547371523929183496571357141222629604152602242499947800751483666011659085269329448018586611602019704515767874131768906115130298, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 3 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 3 761 (6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 3 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 3 761 ((6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1)/13) = 2766088470212702385276755694507222179983184414029284962878286017768106552904436202705732096210921400774547371523929183496571357141222629604152602242499947800751483666011659085269329448018586611602019704515767874131768906115130298 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p19 h
    subst q
    refine ⟨2, 3246478551407867264785778240944969573168475541370814516562201646310836204873371237363037564177097350040167377686262473526833608908284390370731428863986302625841730338414095372441712850870251785897658192248500241705034225953402272, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 (6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 ((6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1)/19) = 3246478551407867264785778240944969573168475541370814516562201646310836204873371237363037564177097350040167377686262473526833608908284390370731428863986302625841730338414095372441712850870251785897658192248500241705034225953402272 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p181 h
    subst q
    refine ⟨2, 1926445632158882434984764605071433899456987432909124268491409389943189549942481947606850057252155432981160795956350864625024547090763626868951327283765862223483574658966624059364754154532237651258713755419165611629107599414535917, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 (6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 ((6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1)/181) = 1926445632158882434984764605071433899456987432909124268491409389943189549942481947606850057252155432981160795956350864625024547090763626868951327283765862223483574658966624059364754154532237651258713755419165611629107599414535917 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1789 h
    subst q
    refine ⟨2, 3136951597540331829504020311420780719214520572220515002035376834914300149610289954748970937676755527801582342258412402499228862904398685205972302198332398856435471283827509452719195135985122527956705901056316445335471090489511229, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 (6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 ((6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1)/1789) = 3136951597540331829504020311420780719214520572220515002035376834914300149610289954748970937676755527801582342258412402499228862904398685205972302198332398856435471283827509452719195135985122527956705901056316445335471090489511229 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2549 h
    subst q
    refine ⟨2, 5046846761781862656364735293395757653370145461346108554081587826736808493667809783833510628196151735492727613574321902998246033703091671627089975839501686458418236632446811464216313195031449894419315974553796426232436329078950134, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 (6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 ((6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1)/2549) = 5046846761781862656364735293395757653370145461346108554081587826736808493667809783833510628196151735492727613574321902998246033703091671627089975839501686458418236632446811464216313195031449894419315974553796426232436329078950134 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2917 h
    subst q
    refine ⟨2, 3856858753136038948459907502885954258982656149935955435082343146763600047601388305505681505867122992825253403510597024464244637406053600225237708696483243242067137157565445658182154207359439200173052807992594440201618628383751078, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 (6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 ((6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1)/2917) = 3856858753136038948459907502885954258982656149935955435082343146763600047601388305505681505867122992825253403510597024464244637406053600225237708696483243242067137157565445658182154207359439200173052807992594440201618628383751078 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p8017 h
    subst q
    refine ⟨2, 1051388618560946014051020058229932172769356622296293640020598537133878224948379947917516406221855702089734520812805985009055311594206497351294893999258038117712893444159990986402264222023049152712936687224406671654723227223485796, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 (6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 ((6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1)/8017) = 1051388618560946014051020058229932172769356622296293640020598537133878224948379947917516406221855702089734520812805985009055311594206497351294893999258038117712893444159990986402264222023049152712936687224406671654723227223485796 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p20479 h
    subst q
    refine ⟨2, 1168115541292434715264550842920467117350389364330300426125796512790433443659806917200302898196264768144815306873592180578323852977631977715249707921072124590932778705164680355565201510068306594071945197471271680877903829819521431, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 (6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 ((6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1)/20479) = 1168115541292434715264550842920467117350389364330300426125796512790433443659806917200302898196264768144815306873592180578323852977631977715249707921072124590932778705164680355565201510068306594071945197471271680877903829819521431 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p6840241 h
    subst q
    refine ⟨2, 5556194274029531570425004382725274275788196282080079608195312459579776064306777898566023361758916265871672708580059460429440940963178739926303445377372713615060493736120405502361645793651790688747400643116204854507577615853797934, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 (6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 ((6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1)/6840241) = 5556194274029531570425004382725274275788196282080079608195312459579776064306777898566023361758916265871672708580059460429440940963178739926303445377372713615060493736120405502361645793651790688747400643116204854507577615853797934 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p482408287 h
    subst q
    refine ⟨2, 4361199658226060812176398751600232542506286412040126676662619120647675085416102542740345508307122553445290733465793618250252545579006269949502637273097491661992945644416128276216728508148497699493066996171296920278214347715108036, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 (6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 ((6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1)/482408287) = 4361199658226060812176398751600232542506286412040126676662619120647675085416102542740345508307122553445290733465793618250252545579006269949502637273097491661992945644416128276216728508148497699493066996171296920278214347715108036 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2918218291 h
    subst q
    refine ⟨2, 2097020376092463537992647521040110516364204896080989880242675349371575490170661080283484996054995998018986073571294093454331284011299555903542393696250201980091113978285970598751104248613646563740356482007237211016544892315496015, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 (6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 ((6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1)/2918218291) = 2097020376092463537992647521040110516364204896080989880242675349371575490170661080283484996054995998018986073571294093454331284011299555903542393696250201980091113978285970598751104248613646563740356482007237211016544892315496015 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p16708231 h
    subst q
    refine ⟨2, 5596719743728167382241084667934785554306406797034472470559172699081351454995451116373028646942027715281506144348911879147703657048258327591863863463958363210775946223837088731868764679418299243271992194756112904430934475325392104, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 (6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 ((6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1)/16708231) = 5596719743728167382241084667934785554306406797034472470559172699081351454995451116373028646942027715281506144348911879147703657048258327591863863463958363210775946223837088731868764679418299243271992194756112904430934475325392104 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2096405008266615564253 h
    subst q
    refine ⟨2, 6121224728986592437667024516355177622746186186287836875455650758650970779179086475446908766957777279649010370538065301129112818318550993323010755228850055238269367619721592971378378998413354491620766315181079959615253628626229181, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 (6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 ((6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1)/2096405008266615564253) = 6121224728986592437667024516355177622746186186287836875455650758650970779179086475446908766957777279649010370538065301129112818318550993323010755228850055238269367619721592971378378998413354491620766315181079959615253628626229181 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1088305908662982621605272299288222763 h
    subst q
    refine ⟨2, 4629801722914637247150169937669506340191844567171605742024087906708848579387927917142749671812007497581732868286416157940591316576380284846973169498701555721926723535461407108603074927691384354877417739950694463318405467516875740, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 (6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 _ (by decide),
        show power 6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419 2 761 ((6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419-1)/1088305908662982621605272299288222763) = 4629801722914637247150169937669506340191844567171605742024087906708848579387927917142749671812007497581732868286416157940591316576380284846973169498701555721926723535461407108603074927691384354877417739950694463318405467516875740 by decide +kernel]
end FiveD193
