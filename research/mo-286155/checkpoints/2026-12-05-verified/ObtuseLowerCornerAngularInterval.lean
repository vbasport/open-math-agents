import MirrorDirectionInterval
import ObtuseFarCornerBounds

namespace OMA.S_mo_286155.ObtuseLowerCornerAngularInterval

open MirrorTipConventions MirrorInteriorLeg TrapezoidBase ObtuseWedgePhase
open ObtuseApexEscapeFan ObtuseDirectTipAim ObtuseDirectTipEscape ObtuseHorizontalProbe
open ReflectingCornerEscapeFan ObtuseIntermediateProbeEscape ObtuseFarCornerBounds
open ReflectingPolynomialCertificate ReflectingPolynomialCertificate.DirectionInterval

private def farHeight : Linear := ⟨1,23/5⟩

private def ranges (rightFloor nearCover : ℚ) (i : Fin 4) : ContactRange :=
  match i.val with
  | 0 => ⟨.tilt (-(3/5)),⟨none,none⟩,some (.const 0,.const 1)⟩
  | 1 => ⟨.tilt (17/10),⟨some (.const rightFloor),none⟩,some (.const (11/100),.const 1)⟩
  | 2 => ⟨.flat (.const 1),⟨some (.const (1/25)),some (.const (17/10))⟩,
      some (.const nearCover,.const (1/2))⟩
  | _ => ⟨.flat farHeight,⟨none,none⟩,none⟩

/-- Endpoint bounds for an escape through the lower opening. Neither endpoint
of the far mirror is restricted. The left tilt has no lower limit. -/
structure LowerCornerCover (ms : Fin 4 → Mirror) (rightFloor nearCover : ℝ) : Prop where
  apex : min (ms 0).startPoint.2 (ms 0).endPoint.2≤0
  leftTop : 1≤max (ms 0).startPoint.2 (ms 0).endPoint.2
  rightFloor_le : rightFloor≤min (ms 1).startPoint.2 (ms 1).endPoint.2
  rightFloor_ge : min (ms 1).startPoint.2 (ms 1).endPoint.2≤11/100
  rightTop : 1≤max (ms 1).startPoint.2 (ms 1).endPoint.2
  nearFloor_le : (1/25:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1
  nearFloor_ge : min (ms 2).startPoint.1 (ms 2).endPoint.1≤nearCover
  nearCeiling_le : (1/2:ℝ)≤max (ms 2).startPoint.1 (ms 2).endPoint.1
  nearCeiling_ge : max (ms 2).startPoint.1 (ms 2).endPoint.1≤17/10

private theorem member_of_support_coordinate {f : Support} {u : ℝ} {m : Mirror} {z : Point}
    (fits : f.fits u m) :
    z∈m.closedSegment ↔ f.signedReal u z=0 ∧
      min (f.coordReal m.startPoint) (f.coordReal m.endPoint)≤f.coordReal z ∧
      f.coordReal z≤max (f.coordReal m.startPoint) (f.coordReal m.endPoint) := by
  cases f with
  | tilt p =>
    constructor
    · intro hit
      exact ⟨side_at_closed_point fits hit,height_range hit⟩
    · rintro ⟨line,lo,hi⟩
      have eq : z.1=(p:ℝ)*z.2 := sub_eq_zero.mp line
      have hit := tilted_closed fits lo hi
      simp only [Support.coordReal] at hit
      rwa [←eq] at hit
  | flat h =>
    constructor
    · intro hit
      have level := level_at_closed_point fits hit
      exact ⟨sub_eq_zero.mpr level, (ObtuseCornerReduction.horizontal_closed fits z.1).mp (by rwa [←level])⟩
    · rintro ⟨line,lo,hi⟩
      have level : z.2=h.at u := sub_eq_zero.mp line
      have hit := (ObtuseCornerReduction.horizontal_closed fits z.1).mpr ⟨lo,hi⟩
      rwa [←level] at hit

theorem range_fits_of_endpoint_bounds {c : ContactRange} {u : ℝ} {m : Mirror}
    (line : c.face.fits u m)
    (limits :
      c.possible.holds u (min (c.face.coordReal m.startPoint) (c.face.coordReal m.endPoint)) ∧
      c.possible.holds u (max (c.face.coordReal m.startPoint) (c.face.coordReal m.endPoint)))
    (required : ∀ {lo hi}, c.required=some (lo,hi) →
      min (c.face.coordReal m.startPoint) (c.face.coordReal m.endPoint)≤lo.at u ∧
      hi.at u≤max (c.face.coordReal m.startPoint) (c.face.coordReal m.endPoint)) :
    c.Fits u m := by
  refine ⟨line,?_,?_⟩
  · intro z hit
    obtain ⟨_,lo,hi⟩ := (member_of_support_coordinate line).mp hit
    exact ⟨fun a eq => (limits.1.1 a eq).trans lo,fun a eq => hi.trans (limits.2.2 a eq)⟩
  · intro a b eq z onSupport low high
    obtain ⟨lo,hi⟩ := required eq
    exact (member_of_support_coordinate line).mpr ⟨onSupport,lo.trans low,high.trans hi⟩

@[simp] private theorem fin_three : (3 : Fin 4).val=3 := rfl

private theorem ranges_fit {ms : Fin 4 → Mirror} {K u : ℝ} {rightFloor nearCover : ℚ}
    (layout : Layout ms (-(3/5)) (17/10) 1 K) (heightEq : farHeight.at u=K)
    (cover : LowerCornerCover ms rightFloor nearCover) :
    ∀ i, (ranges rightFloor nearCover i).Fits u (ms i) := by
  intro i
  apply range_fits_of_endpoint_bounds
  · rcases index_values i with rfl | rfl | rfl | rfl
    · simpa [ranges,Support.fits,Rat.cast_neg,Rat.cast_div] using layout.left
    · simpa [ranges,Support.fits,Rat.cast_div] using layout.right
    · simpa [ranges,Support.fits,Linear.const,Linear.at] using layout.near
    · simpa [ranges,Support.fits,heightEq] using layout.far
  · rcases index_values i with rfl | rfl | rfl | rfl
    all_goals simp [ranges,Bounds.holds,Support.coordReal,Linear.const,Linear.at,Rat.cast_div]
    · simpa using And.intro cover.rightFloor_le (cover.rightFloor_le.trans min_le_max)
    · simpa [one_div] using And.intro
        (And.intro cover.nearFloor_le (min_le_max.trans cover.nearCeiling_ge))
        (And.intro (cover.nearFloor_le.trans min_le_max) cover.nearCeiling_ge)
  · intro lo hi eq
    rcases index_values i with rfl | rfl | rfl | rfl
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq.symm)
      simpa [ranges,Support.coordReal,Linear.const,Linear.at] using And.intro cover.apex cover.leftTop
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq.symm)
      simpa [ranges,Support.coordReal,Linear.const,Linear.at,Rat.cast_div] using
        And.intro cover.rightFloor_ge cover.rightTop
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq.symm)
      simpa [ranges,Support.coordReal,Linear.const,Linear.at,Rat.cast_div] using
        And.intro cover.nearFloor_ge cover.nearCeiling_le
    · contradiction

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem interval_checked :
    SourceBox.check (ranges (1/25) (2/25)) 5
      (launch (5229/3125) (249/250) (-1) (23/100) (29/125))=true := by
  decide +kernel

/-- At the test source, this interval escapes without any restriction on the
length or position of the far mirror along its horizontal support. -/
theorem lower_corner_escape_band {ms : Fin 4 → Mirror} {K s : ℝ}
    (layout : Layout ms (-(3/5)) (17/10) 1 K) (heightHi : K≤28/5)
    (cover : LowerCornerCover ms (1/25) (2/25))
    (lower : (23/100:ℝ)≤s) (upper : s≤29/125) :
    EscapesWithReflectingTips ms ⟨(5229/3125,249/250),(-1,-s)⟩ := by
  let u := (K-1)/(23/5)
  have positive : 0<u := div_pos (sub_pos.mpr layout.heights) (by norm_num)
  have unit : u≤1 := (div_le_one (by norm_num)).mpr (by linarith only [heightHi])
  have height : farHeight.at u=K := by
    have eq : u*(23/5:ℝ)=K-1 := div_mul_cancel₀ _ (by norm_num)
    norm_num [farHeight,Linear.at,Rat.cast_div]
    linarith only [eq]
  have fits : ∀ i, (ranges (1/25) (2/25) i).Fits u (ms i) :=
    ranges_fit layout height (by simpa [Rat.cast_div] using cover)
  have result := escapes_on_Icc positive unit (by norm_num [Rat.cast_div]) Function.surjective_id
    fits interval_checked s (by simpa [Rat.cast_div] using lower) (by simpa [Rat.cast_div] using upper)
  simpa [Rat.cast_div,Rat.cast_neg] using result

/-- At the test source with far height above five, trapping requires the
right tilt to start below 0.04 or the near mirror to start right of 0.08. -/
theorem trap_requires_lower_right_or_shorter_near {ms : Fin 4 → Mirror} {K : ℝ}
    (geo : Layout ms (-(3/5)) (17/10) 1 K) (tall : 5<K)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧
      EscapesWithReflectingTips ms ⟨(5229/3125,249/250),v⟩) :
    min (ms 1).startPoint.2 (ms 1).endPoint.2<(1/25:ℝ) ∨
      (2/25:ℝ)<min (ms 2).startPoint.1 (ms 2).endPoint.1 := by
  by_contra! bounds
  have yPos : (0:ℝ)<249/250 := by norm_num
  have below : (249/250:ℝ)<1 := by norm_num
  have left : (-(3/5):ℝ)*(249/250)<5229/3125 := by norm_num
  have right : (5229/3125:ℝ)<(17/10)*(249/250) := by norm_num
  have noFan := no_fan_of_no_escape trapped
  apply trapped
  apply original_slopes_escape_by_corner geo yPos below left right disjoint
  intro _ heightHi _ apex nearLo _
  obtain ⟨leftCorner,_,projection⟩ := corners_of_no_fan geo (by norm_num) (by norm_num)
    yPos below (by norm_num) left right disjoint noFan
  have apexLo : min (ms 0).startPoint.2 (ms 0).endPoint.2≤0 := (height_range apex).1
  have leftHi : 1≤max (ms 0).startPoint.2 (ms 0).endPoint.2 := (height_range leftCorner).2
  have rightHi : 1≤max (ms 1).startPoint.2 (ms 1).endPoint.2 := by
    have extent := original_slopes_trap_requires_high_right_top geo yPos below left right disjoint trapped
    linarith only [extent,tall]
  have rightLo := (original_slopes_upper_source_trap_requires_wide_far_and_low_right geo tall
    (by norm_num) (by norm_num) yPos below left right disjoint trapped).2.2
  have nearHi := ObtuseApexDeparture.near_right_extent_of_no_fan geo
    (by norm_num) (by norm_num) (by norm_num) yPos below left right disjoint noFan
  have nearCoversX : (5229/3125:ℝ)≤max (ms 2).startPoint.1 (ms 2).endPoint.1 := by
    have reaches := ((ObtuseCornerReduction.horizontal_closed geo.near _).mp projection).2
    refine (le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr below.le) ?_) ?_)).trans reaches
    · linarith only [right,below,geo.heights]
    · linarith only [below,geo.heights]
  have cover : LowerCornerCover ms (1/25) (2/25) :=
    ⟨apexLo,leftHi,bounds.1,rightLo.le,rightHi,nearLo,bounds.2,
      (by norm_num : (1/2:ℝ)≤5229/3125).trans nearCoversX,by simpa using nearHi.le⟩
  exact ⟨(-1,-(231/1000)),by norm_num,
    lower_corner_escape_band geo heightHi cover (by norm_num) (by norm_num)⟩

#print axioms lower_corner_escape_band
#print axioms trap_requires_lower_right_or_shorter_near

end OMA.S_mo_286155.ObtuseLowerCornerAngularInterval
