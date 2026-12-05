import ObtuseLargeTiltApex
import AdaptiveApexLowerAim

namespace OMA.S_mo_286155.AdaptiveApex

open MirrorInteriorLeg TrapezoidBase ObtuseWedgePhase MirrorTipConventions MirrorEndpointEvents

/-- Fixing an affine chart of directions with independent base and step
vectors, all parameters in a nonempty open interval give an escape. -/
def EscapeFan (ms : Fin 4 → Mirror) (o : Point) : Prop :=
  ∃ base step : Point, ∃ δ>0, orientedArea base step≠0 ∧
    ∀ u∈Set.Ioo (0:ℝ) δ, EscapesWithReflectingTips ms ⟨o,advance base step u⟩

theorem axis_fan {ms : Fin 4 → Mirror} {x y : ℝ} (yPos : 0<y)
    (hyp : ∃ δ>0, ∃ sign : ℝ, (sign=1 ∨ sign= -1) ∧
      ∀ d∈Set.Ioo (0:ℝ) δ, EscapesWithReflectingTips ms (ObtuseApexEscapeFan.aimedAtAxis x y (sign*d))) :
    EscapeFan ms (x,y) := by
  obtain ⟨δ,positive,sign,nonzero,escape⟩ := hyp
  refine ⟨(-x,-y),(sign,0),δ,positive,?_,?_⟩
  · rcases nonzero with rfl | rfl <;> dsimp [orientedArea] <;> linarith only [yPos]
  · intro u hu
    have eq : (⟨(x,y),advance (-x,-y) (sign,0) u⟩ : Ray)=
        ObtuseApexEscapeFan.aimedAtAxis x y (sign*u) := by
      simp [ObtuseApexEscapeFan.aimedAtAxis,advance]
      ring
    rw [eq]
    exact escape u hu

private theorem turn_fan_noncollinear {k : ℝ} {A z : Point} (n : ℕ)
    (positive : 0<orientedArea A z) :
    orientedArea (foldVector k n false (RaySegmentTest.toward z A))
      (foldVector k n false A)≠0 := by
  have unit : pairCos k*pairCos k+(-pairSin k)*(-pairSin k)=1 := by
    nlinarith only [pair_unit k]
  have area : orientedArea (RaySegmentTest.toward z A) A=orientedArea A z := by
    dsimp [orientedArea,RaySegmentTest.toward]
    ring
  change orientedArea
    (turnSteps (pairCos k) (-pairSin k) (RaySegmentTest.toward z A) n)
    (turnSteps (pairCos k) (-pairSin k) A n)≠0
  rw [area_turns unit,area]
  exact positive.ne'

private theorem turn_fan_affine (k : ℝ) (n : ℕ) (A z : Point) (u : ℝ) :
    foldVector k n false (RaySegmentTest.toward z (scalePoint (1+u) A))=
      advance (foldVector k n false (RaySegmentTest.toward z A)) (foldVector k n false A) u := by
  have shift : RaySegmentTest.toward z (scalePoint (1+u) A)=
      advance (RaySegmentTest.toward z A) A u := by
    apply Prod.ext <;> dsimp [RaySegmentTest.toward,scalePoint,advance] <;> ring
  change turnSteps (pairCos k) (-pairSin k) (RaySegmentTest.toward z (scalePoint (1+u) A)) n =
    advance (turnSteps (pairCos k) (-pairSin k) (RaySegmentTest.toward z A) n)
      (turnSteps (pairCos k) (-pairSin k) A n) u
  rw [shift,turnSteps_advance]

/-- The certified multi-pair escape admits an open fan. The same pairs
are retained while the terminal hit moves slightly below the apex. -/
theorem open_fan_large_tilt_with_spans {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (large : 35≤k) (qPos : 0<q) (qHi : q≤1)
    (xLo : -y≤x) (xHi : x<y) (yLo : 0<y) (yHi : y<1) (right : x<q*y)
    (leftSpan : ∀ h∈Set.Icc (0:ℝ) 1, (-k*h,h)∈(ms 0).closedSegment)
    (nearSpan : ∀ a∈Set.Icc (nearRadiusFloor k x-k) (-1/3:ℝ), (a,1)∈(ms 2).closedSegment)
    (disjoint : Disjoint (ms 0).closedSegment (ms 1).closedSegment) :
    EscapeFan ms (x,y) := by
  let m := ms 0
  let low := min m.startPoint.2 m.endPoint.2
  have kPos : 0<k := by linarith only [large]
  have floorPos : 0<nearRadiusFloor k x := near_radius_floor_pos large (by linarith only [xLo,yHi])
  have capPos : 0<k-1/3 := by linarith only [large]
  have left : (-k)*y<x := by
    nlinarith only [xLo,mul_pos (show 0<k-1 by linarith only [large]) yLo]
  have apex : (0,0)∈(ms 0).closedSegment := by simpa using leftSpan 0 (by norm_num)
  by_cases lower : low<0
  · obtain ⟨n,nMin,zX,zY,zHigh,sector,crossings⟩ := large_tilt_chord_with_sector large xLo xHi yLo yHi
    let A : Point := (k,-1)
    let z := turnSteps (pairCos k) (pairSin k) (k+x,y-1) n
    have nPos : 0<n := by omega
    obtain ⟨δ,δPos,continuity⟩ := scale_crossing_bounds floorPos capPos sector crossings
    obtain ⟨g,gPos,gap⟩ := ObtuseApexEscapeFan.right_height_gap geo.right
      (fun hit => Set.disjoint_left.mp disjoint apex hit)
    let d := min δ (min (-low) (g/(3*k)))
    have dPos : 0<d := lt_min δPos
      (lt_min (neg_pos.mpr lower) (div_pos gPos (by linarith only [kPos])))
    let base := foldVector k n false (RaySegmentTest.toward z A)
    let step := foldVector k n false A
    have az : 0<orientedArea A z := sector.1
    refine ⟨base,step,d,dPos,turn_fan_noncollinear n az,?_⟩
    intro u hu
    let factor := 1+u
    let target := scalePoint factor A
    have uPos : 0<u := hu.1
    have uHi : u<d := hu.2
    have past : 1<factor := by dsimp [factor]; linarith only [uPos]
    have near : factor<1+δ := by
      dsimp [factor]
      linarith only [uHi.trans_le (min_le_left δ (min (-low) (g/(3*k))))]
    have hitBounds : CrossingBounds k x target z n := continuity factor past.le near
    have shallow : factor-1<g/(3*k) := by
      have upper := (min_le_right δ (min (-low) (g/(3*k)))).trans (min_le_right _ _)
      dsimp [factor]
      linarith only [uHi,upper]
    have lowBound : low<1-factor := by
      have upper := (min_le_right δ (min (-low) (g/(3*k)))).trans (min_le_left _ _)
      dsimp [factor]
      linarith only [uHi,upper]
    have mHi : 0≤max m.startPoint.2 m.endPoint.2 := by
      obtain ⟨b,bLo,bHi,point⟩ := apex
      have co := congrArg Prod.snd point
      change 0=m.startPoint.2+b*(m.endPoint.2-m.startPoint.2) at co
      have bounds := add_le_add (mul_le_mul_of_nonneg_left (le_max_left m.startPoint.2 m.endPoint.2)
        (sub_nonneg.mpr bHi)) (mul_le_mul_of_nonneg_left (le_max_right m.startPoint.2 m.endPoint.2) bLo)
      nlinarith only [co,bounds]
    have present : (k*(factor-1),1-factor)∈(ms 0).closedSegment := by
      rw [show k*(factor-1)=(-k)*(1-factor) by ring]
      exact ObtuseDirectTipEscape.tilted_closed geo.left lowBound.le
        ((sub_neg.mpr past).le.trans mHi)
    have old : 0≤sideValue q (reflected (ms 0) (RaySegmentTest.toward z A)) := by
      change z.1≤1 at zX
      change 0<z.2 at zY
      change z.2≤k+1 at zHigh
      have fast := outgoing_dominates geo.left large
        (show k-1≤k-z.1 by linarith only [zX]) (show 0<1+z.2 by linarith only [zY])
        (show 1+z.2≤k+2 by linarith only [zHigh])
      have direction : RaySegmentTest.toward z A=(k-z.1,-(1+z.2)) := by
        apply Prod.ext
        · rfl
        · dsimp [RaySegmentTest.toward,A]
          ring
      rw [direction]
      apply sub_nonneg.mpr
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) qPos.le).trans
        ((mul_le_mul_of_nonneg_right qHi (abs_nonneg _)).trans_lt (by simpa using fast)).le
    let nearTime := crossingParameter target z (1,0)
    let last := foldedRay k 0 false target z nearTime
    have Tpos : 0<nearTime := (hitBounds 0 nPos).1
    have land : advance last.origin last.direction nearTime=(k*(factor-1),1-factor) := by
      have geometry := advance_foldedRay k 0 false target z 0 nearTime
      rw [sub_zero] at geometry
      have endpoint : (foldedRay k 0 false target z 0).origin=(k*(factor-1),1-factor) := by
        apply Prod.ext
        · simp [foldedRay,foldPoint,foldVector,blend,turnSteps,target,scalePoint,A]
          ring
        · simp [foldedRay,foldPoint,foldVector,blend,turnSteps,target,scalePoint,A]
          ring
      exact geometry.trans endpoint
    have terminal (height : last.origin.2=1) (margin : last.origin.1≤-1/3)
        (inside : 0<sideValue (-k) last.origin) : EscapesWithReflectingTips ms last :=
      escape_after_lower_aim geo kPos qPos past Tpos gPos shallow gap z height margin inside rfl land present old
    let s := foldedRay k n false target z 1
    have follows : EscapesWithReflectingTips ms s :=
      escape_after_folded_pairs geo kPos capPos qPos yHi left right floorPos
        leftSpan nearSpan target nPos hitBounds terminal
    have origin : s.origin=(x,y) := by
      change foldPoint k n false (blend target z 1)=(x,y)
      rw [show blend target z 1=z by simp [blend]]
      exact fold_source n
    have direction : s.direction=advance base step u := turn_fan_affine k n A z u
    have rayEq : s=⟨(x,y),advance base step u⟩ := ray_eq origin direction
    exact rayEq ▸ follows
  · have tips : (0,0)=m.startPoint ∨ (0,0)=m.endPoint := by
      obtain ⟨b,bLo,bHi,point⟩ := apex
      have co := congrArg Prod.snd point
      change 0=m.startPoint.2+b*(m.endPoint.2-m.startPoint.2) at co
      have bounds := add_le_add (mul_le_mul_of_nonneg_left (min_le_left m.startPoint.2 m.endPoint.2)
        (sub_nonneg.mpr bHi)) (mul_le_mul_of_nonneg_left (min_le_right m.startPoint.2 m.endPoint.2) bLo)
      have eq : low=0 := by dsimp [low] at *; nlinarith only [lower,co,bounds]
      dsimp [low] at eq
      rcases le_total m.startPoint.2 m.endPoint.2 with order | order
      · rw [min_eq_left order] at eq
        have actual : (ms 0).startPoint.2=0 := eq
        exact Or.inl (Prod.ext (by simpa [m,actual] using geo.left.1.symm) eq.symm)
      · rw [min_eq_right order] at eq
        have actual : (ms 0).endPoint.2=0 := eq
        exact Or.inr (Prod.ext (by simpa [m,actual] using geo.left.2.symm) eq.symm)
    exact axis_fan yLo (ObtuseApexEscapeFan.open_escape_fan_at_apex_tip geo yLo yHi left right tips disjoint)

theorem open_fan_of_direct_cutoff {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : Disjoint (ms 0).closedSegment (ms 1).closedSegment)
    (source : x≤ObtuseDirectApexRegion.sourceCutoff k q*y) : EscapeFan ms (x,y) :=
  axis_fan yPos (ObtuseApexEscapeFan.open_escape_fan_of_cutoff
    geo kPos qPos wide yPos below left right apex disjoint source)

theorem affine_directions_separated {base step : Point} (noncollinear : orientedArea base step≠0)
    {u v : ℝ} (distinct : u≠v) :
    orientedArea (advance base step u) (advance base step v)≠0 := by
  have area : orientedArea (advance base step u) (advance base step v)=(v-u)*orientedArea base step := by
    dsimp [orientedArea,advance]
    ring
  rw [area]
  exact mul_ne_zero (sub_ne_zero.mpr distinct.symm) noncollinear

#print axioms open_fan_large_tilt_with_spans

end OMA.S_mo_286155.AdaptiveApex
