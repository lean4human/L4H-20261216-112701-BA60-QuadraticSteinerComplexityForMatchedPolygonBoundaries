import Mathlib
import Target

open Set

/-- The two crossing directions enclose an open neighborhood inside the convex set. -/
theorem crossing_directions_interior {S : Set CTPoint} (convex : Convex ℝ S)
    {x u v : CTPoint}
    (uLeft : x - u ∈ S) (uRight : x + u ∈ S)
    (vLeft : x - v ∈ S) (vRight : x + v ∈ S)
    (transverse : u.1 * v.2 - u.2 * v.1 ≠ 0) : x ∈ interior S := by
  let det := u.1 * v.2 - u.2 * v.1
  have detNe : det ≠ 0 := transverse
  let coeffU (z : CTPoint) := ((z.1 - x.1) * v.2 - (z.2 - x.2) * v.1) / det
  let coeffV (z : CTPoint) := (u.1 * (z.2 - x.2) - u.2 * (z.1 - x.1)) / det
  let W : Set CTPoint := {z | |coeffU z| < 1 / 2 ∧ |coeffV z| < 1 / 2}
  have contU : Continuous coeffU := by dsimp [coeffU]; fun_prop
  have contV : Continuous coeffV := by dsimp [coeffV]; fun_prop
  have openW : IsOpen W :=
    (isOpen_lt contU.abs continuous_const).inter (isOpen_lt contV.abs continuous_const)
  have centerW : x ∈ W := by
    change |coeffU x| < 1 / 2 ∧ |coeffV x| < 1 / 2
    norm_num [coeffU, coeffV]
  have inside {w : CTPoint} (left : x - w ∈ S) (right : x + w ∈ S)
      {s : ℝ} (hs : |s| < 1 / 2) : x + (2 * s) • w ∈ S := by
    obtain ⟨lo, hi⟩ := abs_lt.mp hs
    have combo := convex left right (by linarith : 0 ≤ 1 / 2 - s)
      (by linarith : 0 ≤ 1 / 2 + s) (by ring : (1 / 2 - s) + (1 / 2 + s) = 1)
    have eq : (1 / 2 - s) • (x - w) + (1 / 2 + s) • (x + w) = x + (2 * s) • w := by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    exact eq ▸ combo
  have subset : W ⊆ S := by
    intro z hz
    change |coeffU z| < 1 / 2 ∧ |coeffV z| < 1 / 2 at hz
    have left := inside uLeft uRight hz.1
    have right := inside vLeft vRight hz.2
    have combo := convex left right (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have first : x.1 + coeffU z * u.1 + coeffV z * v.1 = z.1 := by
      dsimp [coeffU, coeffV]
      field_simp [detNe]
      dsimp [det]
      ring
    have second : x.2 + coeffU z * u.2 + coeffV z * v.2 = z.2 := by
      dsimp [coeffU, coeffV]
      field_simp [detNe]
      dsimp [det]
      ring
    have eq : (1 / 2 : ℝ) • (x + (2 * coeffU z) • u) +
        (1 / 2 : ℝ) • (x + (2 * coeffV z) • v) = z := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        linarith only [first]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        linarith only [second]
    exact eq ▸ combo
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (openW.mem_nhds centerW) subset)

#print axioms crossing_directions_interior

private theorem segment_steps_in_set {S : Set CTPoint} (convex : Convex ℝ S)
    {a b x : CTPoint} (aMem : a ∈ S) (bMem : b ∈ S)
    (xMem : x ∈ openSegment ℝ a b) :
    ∃ e : ℝ, 0 < e ∧ x - e • (b - a) ∈ S ∧ x + e • (b - a) ∈ S := by
  obtain ⟨s,t,sPos,tPos,sum,eq⟩ := xMem
  let e := min s t
  have ePos : 0 < e := lt_min sPos tPos
  have hs : e ≤ s := min_le_left s t
  have ht : e ≤ t := min_le_right s t
  refine ⟨e, ePos, ?_, ?_⟩
  · have together := convex aMem bMem (by linarith : 0 ≤ s + e)
      (sub_nonneg.mpr ht) (by linarith : (s + e) + (t - e) = 1)
    convert together using 1
    rw [← eq]
    ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  · have together := convex aMem bMem (sub_nonneg.mpr hs)
      (by linarith : 0 ≤ t + e) (by linarith : (s - e) + (t + e) = 1)
    convert together using 1
    rw [← eq]
    ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- A transverse intersection of open chords is interior to the reference polygon. -/
theorem transverse_open_chords_interior {S : Set CTPoint} (convex : Convex ℝ S)
    {a b c d x : CTPoint} (aMem : a ∈ S) (bMem : b ∈ S)
    (cMem : c ∈ S) (dMem : d ∈ S)
    (ab : x ∈ openSegment ℝ a b) (cd : x ∈ openSegment ℝ c d)
    (transverse : (b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1) ≠ 0) :
    x ∈ interior S := by
  obtain ⟨e, ePos, eLeft, eRight⟩ := segment_steps_in_set convex aMem bMem ab
  obtain ⟨f, fPos, fLeft, fRight⟩ := segment_steps_in_set convex cMem dMem cd
  refine crossing_directions_interior convex eLeft eRight fLeft fRight ?_
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  have factored :
      e * (b.1 - a.1) * (f * (d.2 - c.2)) - e * (b.2 - a.2) * (f * (d.1 - c.1)) =
      (e * f) * ((b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1)) := by ring
  rw [factored]
  exact mul_ne_zero (mul_ne_zero ePos.ne' fPos.ne') transverse

#print axioms transverse_open_chords_interior
