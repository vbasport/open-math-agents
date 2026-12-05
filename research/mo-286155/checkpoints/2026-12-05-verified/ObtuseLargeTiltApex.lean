import AdaptiveApexHit

namespace OMA.S_mo_286155.AdaptiveApex

open MirrorInteriorLeg TrapezoidBase ObtuseWedgePhase MirrorTipConventions MirrorEndpointEvents
open MirrorAffineBounds (Box)

theorem ray_eq {a b : Ray} (origin : a.origin=b.origin)
    (direction : a.direction=b.direction) : a=b := by
  cases a
  cases b
  simp_all

/-- The ordered prefix of left and near contacts is independent of
how the ray escapes from the last near contact. -/
theorem escape_after_folded_pairs_at {ms : Fin 4 → Mirror} {k q K x y floor : ℝ}
    (geo : Layout ms (-k) q 1 K) (kPos : 0<k) (capPos : 0<k-1/3)
    (qPos : 0<q) (yHi : y<1) (sourceLeft : (-k)*y<x) (right : x<q*y)
    (floorPos : 0<floor)
    (leftSpan : ∀ h∈Set.Icc (0:ℝ) 1, (-k*h,h)∈(ms 0).closedSegment)
    (nearSpan : ∀ a∈Set.Icc (floor-k) (-1/3:ℝ), (a,1)∈(ms 2).closedSegment)
    (A : Point) {n : ℕ} (nPos : 0<n) :
    let z := turnSteps (pairCos k) (pairSin k) (k+x,y-1) n
    let c₀ := crossingParameter A z (1,0)
    let r := foldedRay k 0 false A z c₀
    CrossingBoundsAt k floor A z n →
    (r.origin.2=1 → r.origin.1≤-1/3 → 0<sideValue (-k) r.origin →
      EscapesWithReflectingTips ms r) →
    EscapesWithReflectingTips ms (foldedRay k n false A z 1) := by
  dsimp only
  intro crossings continuation
  let c := pairCos k
  let s := pairSin k
  let z := turnSteps c s (k+x,y-1) n
  let C := turnSteps c s (1,0)
  let P := turnSteps c s (k,1)
  let tc (i : ℕ) := crossingParameter A z (C i)
  let tp (i : ℕ) := crossingParameter A z (P i)
  let E (i : ℕ) := foldedRay k i false A z
  let O (i : ℕ) := foldedRay k i true A z
  have unit : c*c+s*s=1 := pair_unit k
  have left (i : ℕ) (hi : i<n) :
      (O i (tp i)).origin=(E (i+1) (tp i)).origin ∧
      (O i (tp i)).origin∈(ms 0).closedSegment ∧
      InTriangle (-k) q 1 (O i (tp i)).origin ∧
      sideValue q (O i (tp i)).origin<0 ∧ (O i (tp i)).origin.2<1 := by
    obtain ⟨_,_,_,_,_,⟨b,bPos,land⟩,_,_,cap⟩ := crossings i hi
    change blend A z (tp i)=scalePoint b (P i) at land
    change dot (blend A z (tp i)) (blend A z (tp i))<k*k+1 at cap
    rw [land] at cap
    have norm : dot (P i) (P i)=k*k+1 :=
      (turns_preserve_squared_radius unit (k,1) i).trans (by simp [dot])
    have scaled : dot (scalePoint b (P i)) (scalePoint b (P i))=b*b*dot (P i) (P i) := by
      dsimp [scalePoint,dot]
      ring
    rw [scaled,norm] at cap
    have small : b<1 := by
      have positive : 0<k*k+1 := by nlinarith only [sq_nonneg k]
      by_contra! many
      have squared : 0≤b*b-1 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr many) (by linarith only [bPos] : 0≤b+1)]
      nlinarith only [cap,mul_nonneg squared positive.le]
    have locO : (O i (tp i)).origin=(-k*(1-b),1-b) := by
      change foldPoint k i true (blend A z (tp i))=_
      rw [land]
      exact fold_scaled_left k b i
    have locE : (E (i+1) (tp i)).origin=(-k*(1-b),1-b) := by
      change foldPoint k (i+1) false (blend A z (tp i))=_
      rw [land]
      exact fold_scaled_left_next k b i
    refine ⟨locO.trans locE.symm,?_⟩
    rw [locO]
    exact ⟨leftSpan (1-b) ⟨by linarith only [small],by linarith only [bPos]⟩,
      tilted_point kPos qPos bPos small⟩
  have near (i : ℕ) (hi : i<n) :
      (E i (tc i)).origin=(O i (tc i)).origin ∧
      (E i (tc i)).origin∈(ms 2).closedSegment ∧
      InTriangle (-k) q 1 (E i (tc i)).origin ∧
      0<sideValue (-k) (E i (tc i)).origin ∧ sideValue q (E i (tc i)).origin<0 ∧
      (E i (tc i)).origin.2=1 ∧ (E i (tc i)).origin.1≤-1/3 := by
    obtain ⟨_,_,_,_,⟨a,aPos,land⟩,_,lower,cap,_⟩ := crossings i hi
    change blend A z (tc i)=scalePoint a (C i) at land
    change floor^2<dot (blend A z (tc i)) (blend A z (tc i)) at lower
    change dot (blend A z (tc i)) (blend A z (tc i))<(k-1/3)^2 at cap
    have norm : dot (C i) (C i)=1 :=
      (turns_preserve_squared_radius unit (1,0) i).trans (by norm_num [dot])
    have scaled : dot (scalePoint a (C i)) (scalePoint a (C i))=a*a*dot (C i) (C i) := by
      dsimp [scalePoint,dot]
      ring
    rw [land,scaled,norm,mul_one] at lower cap
    have small : a<k-1/3 := by
      by_contra! many
      nlinarith only [cap,mul_nonneg (sub_nonneg.mpr many)
        (show 0≤a+(k-1/3) by linarith only [aPos,capPos])]
    have enough : floor<a := by
      by_contra! short
      nlinarith only [lower,mul_nonneg (sub_nonneg.mpr short)
        (add_nonneg floorPos.le aPos.le)]
    have fold (h : Bool) : foldPoint k i h (blend A z (tc i))=(a-k,1) := by
      rw [land]
      exact fold_scaled_near k a i h
    have locE : (E i (tc i)).origin=(a-k,1) := fold false
    have locO : (O i (tc i)).origin=(a-k,1) := fold true
    refine ⟨locE.trans locO.symm,?_⟩
    rw [locE]
    exact ⟨nearSpan (a-k) ⟨by linarith only [enough],by linarith only [small]⟩,
      (near_point qPos aPos (by linarith only [small])).1,
      (near_point qPos aPos (by linarith only [small])).2.1,
      (near_point qPos aPos (by linarith only [small])).2.2,
      rfl,by dsimp; linarith only [small]⟩
  have followNear (i : ℕ) (hi : i<n)
      (rest : EscapesWithReflectingTips ms (E i (tc i))) :
      EscapesWithReflectingTips ms (O i (tp i)) := by
    obtain ⟨same,member,inside,pStrict,_,_,_⟩ := near i hi
    obtain ⟨_,_,start,qStrict,height⟩ := left i hi
    have ordered : tc i<tp i := (crossings i hi).2.1
    have land := (advance_foldedRay k i true A z (tc i) (tp i)).trans same.symm
    have first := first_folded_near geo (sub_pos.mpr ordered) land member inside start pStrict qStrict height
    have next : afterHit (O i (tp i)) (ms 2) (tp i-tc i)=E i (tc i) := by
      have direction := fold_near_reflection geo.near k i (RaySegmentTest.toward z A)
      exact ray_eq land direction
    exact escape_prepend_hit first (next.symm ▸ rest)
  have followLeft (i : ℕ) (hi : i<n) (t : ℝ) (ordered : tp i<t)
      (start : InTriangle (-k) q 1 (E (i+1) t).origin)
      (pStrict : 0<sideValue (-k) (E (i+1) t).origin)
      (qStrict : sideValue q (E (i+1) t).origin<0)
      (rest : EscapesWithReflectingTips ms (O i (tp i))) :
      EscapesWithReflectingTips ms (E (i+1) t) := by
    obtain ⟨same,member,inside,_,height⟩ := left i hi
    have land := (advance_foldedRay k (i+1) false A z (tp i) t).trans same.symm
    have first := first_folded_left geo (sub_pos.mpr ordered) land member inside start pStrict qStrict height
    have next : afterHit (E (i+1) t) (ms 0) (t-tp i)=O i (tp i) := by
      have direction := fold_left_reflection geo.left i (RaySegmentTest.toward z A)
      exact ray_eq land direction
    exact escape_prepend_hit first (next.symm ▸ rest)
  have base : EscapesWithReflectingTips ms (E 0 (tc 0)) := by
    obtain ⟨_,_,_,pStrict,_,height,margin⟩ := near 0 nPos
    exact continuation height margin pStrict
  have path (i : ℕ) (hi : i<n) : EscapesWithReflectingTips ms (E i (tc i)) := by
    induction i with
    | zero => exact base
    | succ i ih =>
      have inside : i<n := by omega
      have order : tp i<tc (i+1) := (crossings i inside).2.2.2.1 hi
      obtain ⟨_,_,start,pStrict,qStrict,_,_⟩ := near (i+1) hi
      exact followLeft i inside (tc (i+1)) order start pStrict qStrict
        (followNear i inside (ih inside))
  let final := n-1
  have finalLt : final<n := by dsimp [final]; omega
  have finalEq : final+1=n := by dsimp [final]; omega
  have ordered : tp final<1 := (crossings final finalLt).2.2.1
  have src : (E (final+1) 1).origin=(x,y) := by
    rw [finalEq]
    have finish : blend A z 1=z := by simp [blend]
    change foldPoint k n false (blend A z 1)=(x,y)
    rw [finish]
    exact fold_source n
  have srcLeft : 0<sideValue (-k) (E (final+1) 1).origin := by
    rw [src]
    exact sub_pos.mpr sourceLeft
  have srcRight : sideValue q (E (final+1) 1).origin<0 := by rw [src]; exact sub_neg.mpr right
  have start : InTriangle (-k) q 1 (E (final+1) 1).origin :=
    ⟨srcLeft.le,srcRight.le,by rw [src]; linarith only [yHi]⟩
  have escape := followLeft final finalLt 1 ordered start srcLeft srcRight
    (followNear final finalLt (path final finalLt))
  simpa only [E,finalEq] using escape

theorem escape_after_folded_pairs {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (kPos : 0<k) (capPos : 0<k-1/3)
    (qPos : 0<q) (yHi : y<1) (sourceLeft : (-k)*y<x) (right : x<q*y)
    (floorPos : 0<nearRadiusFloor k x)
    (leftSpan : ∀ h∈Set.Icc (0:ℝ) 1, (-k*h,h)∈(ms 0).closedSegment)
    (nearSpan : ∀ a∈Set.Icc (nearRadiusFloor k x-k) (-1/3:ℝ), (a,1)∈(ms 2).closedSegment)
    (A : Point) {n : ℕ} (nPos : 0<n) :
    let z := turnSteps (pairCos k) (pairSin k) (k+x,y-1) n
    let c₀ := crossingParameter A z (1,0)
    let r := foldedRay k 0 false A z c₀
    CrossingBounds k x A z n →
    (r.origin.2=1 → r.origin.1≤-1/3 → 0<sideValue (-k) r.origin →
      EscapesWithReflectingTips ms r) →
    EscapesWithReflectingTips ms (foldedRay k n false A z 1) :=
  escape_after_folded_pairs_at geo kPos capPos qPos yHi sourceLeft right floorPos
    leftSpan nearSpan A nPos

theorem escape_large_tilt_with_spans {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (large : 35≤k) (qPos : 0<q) (qHi : q≤1)
    (xLo : -y≤x) (xHi : x<y) (yLo : 0<y) (yHi : y<1)
    (right : x<q*y)
    (leftSpan : ∀ h∈Set.Icc (0:ℝ) 1, (-k*h,h)∈(ms 0).closedSegment)
    (nearSpan : ∀ a∈Set.Icc (nearRadiusFloor k x-k) (-1/3:ℝ), (a,1)∈(ms 2).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  obtain ⟨n, nMin, zx, zy, zMax, crossings⟩ := large_tilt_chord large xLo xHi yLo yHi
  let A : Point := (k,-1)
  let z := turnSteps (pairCos k) (pairSin k) (k+x,y-1) n
  let C := turnSteps (pairCos k) (pairSin k) (1,0)
  let tc := crossingParameter A z (C 0)
  let E := foldedRay k 0 false A z
  have kPos : 0<k := by linarith only [large]
  have zeroLt : 0<n := by omega
  have base (height : (E tc).origin.2=1) (xBound : (E tc).origin.1≤-1/3)
      (pStrict : 0<sideValue (-k) (E tc).origin) : EscapesWithReflectingTips ms (E tc) := by
    have qStrict : sideValue q (E tc).origin<0 := by
      dsimp [sideValue]
      rw [height]
      linarith only [xBound,qPos]
    have start : InTriangle (-k) q 1 (E tc).origin := ⟨pStrict.le,qStrict.le,height.le⟩
    have ordered : 0<tc := (crossings 0 zeroLt).1
    have apexPoint : (E 0).origin=(0,0) := by simp [E,foldedRay,foldPoint,foldVector,turnSteps,blend,A]
    have land : advance (E tc).origin (E tc).direction (tc)=(0,0) := by
      have advance := advance_foldedRay k 0 false A z 0 (tc)
      change _=(E 0).origin at advance
      simpa only [sub_zero,apexPoint] using advance
    have apexPresent : (0,0)∈(ms 0).closedSegment := by
      simpa using leftSpan 0 (by norm_num)
    have apexIn : InTriangle (-k) q 1 (0,0) := by simp [InTriangle,sideValue]
    have first := first_folded_left geo ordered land apexPresent apexIn start pStrict qStrict (by norm_num)
    let r := afterHit (E tc) (ms 0) (tc)
    have rpoint : r.origin=(0,0) := land
    have zLeft : z.1≤1 := zx
    have zUp : 0<z.2 := zy
    have zBound : z.2≤k+1 := zMax
    have outward := outgoing_dominates geo.left large
      (show k-1≤k-z.1 by linarith only [zLeft]) (show 0<1+z.2 by linarith only [zUp])
      (show 1+z.2≤k+2 by linarith only [zBound])
    have rdir : r.direction=reflected (ms 0) (k-z.1,-(1+z.2)) := by
      change reflected (ms 0) (k-z.1,-1-z.2)=_
      rw [show (-1:ℝ)-z.2=-(1+z.2) by ring]
    have dominance : q*|r.direction.2|<r.direction.1 := by
      rw [rdir]
      exact ((mul_le_mul_of_nonneg_right qHi (abs_nonneg _)).trans_lt (by simpa using outward))
    have escape := ReflectingApexDrift.escape geo (neg_neg_of_pos kPos) qPos one_pos
      (Or.inl rpoint) dominance
    exact escape_prepend_hit first escape
  have sourceLeft : (-k)*y<x := by
    nlinarith only [xLo,mul_pos (show 0<k-1 by linarith only [large]) yLo]
  let start := foldedRay k n false A z 1
  have escape : EscapesWithReflectingTips ms start := escape_after_folded_pairs geo kPos
    (by linarith only [large]) qPos yHi sourceLeft right
    (near_radius_floor_pos (x:=x) large (by linarith only [xLo,yHi]))
    leftSpan nearSpan A zeroLt crossings base
  have srcOrigin : start.origin=(x,y) := by
    change foldPoint k n false (blend A z 1)=(x,y)
    rw [show blend A z 1=z by simp [blend]]
    exact fold_source n
  have moving : start.direction≠(0,0) := by
    obtain ⟨_,_,p,nonzero,_⟩ := escape
    cases p with
    | nil => exact nonzero
    | hit first _ => intro zero; exact first.1.2.2 (by simp [zero,Mirror.sideRate])
  refine ⟨start.direction,moving,?_⟩
  have changeRay : start=⟨(x,y),start.direction⟩ := ray_eq srcOrigin rfl
  exact changeRay ▸ escape

/-- In the indicated source rectangle, every left tilt of magnitude at
least 35 admits an escape, with all four segment extents arbitrary. -/
theorem escape_large_tilt {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (large : 35≤k) (qPos : 0<q) (qHi : q≤1)
    (wide : 1+(-k)*q≤0) (coverage : K≤2 ∨ x+(-k)*(1-y)≤(-k)/3+11/24)
    (source : sources.contains x y) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_contra trap
  have bounds := source
  norm_num [sources,Box.contains] at bounds
  obtain ⟨xLo,xHi,yLo,yHi⟩ := bounds
  have pNeg : -k<0 := by linarith only [large]
  have yPos : 0<y := by linarith only [yLo]
  have yBelow : y<1 := by linarith only [yHi]
  have inside : (-k)*y<x :=
    (mul_neg_of_neg_of_pos pNeg yPos).trans (by linarith only [xLo])
  obtain ⟨nearLeft,leftAim,rightAim⟩ := ObtuseApexAllSpans.corners_of_trap
    geo pNeg qPos yPos yBelow wide inside right trap
  have atLeft : (-k,1)∈(ms 0).closedSegment := by simpa using nearLeft
  have span := near_interval geo.near pNeg qPos geo.heights coverage source inside right leftAim rightAim
  have xNonneg : 0≤x := by linarith only [xLo]
  have xToY : x<y := right.trans_le (by simpa using mul_le_mul_of_nonneg_right qHi yPos.le)
  exact trap (escape_large_tilt_with_spans geo large qPos qHi (by linarith only [xNonneg,yPos]) xToY yPos yBelow right
    (left_interval apex atLeft) (fun a h => by
      have low : nearRadiusFloor k x-k≤a := h.1
      rw [nearRadiusFloor,if_pos xNonneg] at low
      exact span a ⟨by linarith only [low],by linarith only [h.2]⟩))

/-- The far-corner aims force a common near interval for every right-half
source when the far-to-near separation is suitably bounded. -/
theorem near_interval_right_sources {m : Mirror} {k q K x y : ℝ}
    (line : base m 1) (kPos : 0<k) (qPos : 0<q) (height : 1<K)
    (coverage : K≤1+2*(1-y) ∨ x+(-k)*(1-y)≤(-k)/3+2/3)
    (xLo : 0≤x) (xHi : x<y) (yLo : 0<y) (yHi : y<1) (right : x<q*y)
    (leftAim : (x+(1-y)*((-k)*K-x)/(K-y),1)∈m.closedSegment)
    (rightAim : (x+(1-y)*(q*K-x)/(K-y),1)∈m.closedSegment) :
    ∀ c∈Set.Icc ((-k)/3+2/3) (0:ℝ), (c,1)∈m.closedSegment := by
  have d : 0<K-y := sub_pos.mpr (yHi.trans height)
  have n : 0<1-y := sub_pos.mpr yHi
  have growth : 0≤x+k*y := add_nonneg xLo (mul_nonneg kPos.le yLo.le)
  have leftBound : x+(1-y)*((-k)*K-x)/(K-y)≤(-k)/3+2/3 := by
    rcases coverage with short | margin
    · have formula : x+(1-y)*((-k)*K-x)/(K-y)=-k+((K-1)/(K-y))*(x+k*y) := by
        field_simp [d.ne']
        ring
      rw [formula]
      have ratio : (K-1)/(K-y)≤(2/3:ℝ) := (div_le_iff₀ d).mpr (by linarith only [short])
      have amount : x+k*y≤1+k := by
        have z := mul_le_mul_of_nonneg_left yHi.le kPos.le
        linarith only [xHi,yHi,z]
      have bound := (mul_le_mul_of_nonneg_right ratio growth).trans
        (mul_le_mul_of_nonneg_left amount (by norm_num : (0:ℝ)≤2/3))
      linarith only [bound]
    · have left : (-k)*K-x≤(-k)*(K-y) := by nlinarith only [growth]
      have product := mul_le_mul_of_nonneg_left left n.le
      have compare : (1-y)*((-k)*K-x)/(K-y)≤(-k)*(1-y) :=
        (div_le_iff₀ d).mpr (by nlinarith only [product])
      linarith only [compare,margin]
  have rightBound : 0≤x+(1-y)*(q*K-x)/(K-y) := by
    have qDiff := mul_lt_mul_of_pos_left (yHi.trans height) qPos
    have gain : 0≤(1-y)*(q*K-x)/(K-y) :=
      div_nonneg (mul_nonneg n.le (sub_nonneg.mpr (right.trans qDiff).le)) d.le
    exact add_nonneg xLo gain
  have low := ((ObtuseCornerReduction.horizontal_closed line _).mp leftAim).1
  have high := ((ObtuseCornerReduction.horizontal_closed line _).mp rightAim).2
  intro c span
  exact (ObtuseCornerReduction.horizontal_closed line c).mpr
    ⟨low.trans (leftBound.trans span.1),span.2.trans (rightBound.trans high)⟩

/-- Arbitrary segment lengths and every right-half source under the
far-height or source-margin condition. -/
theorem escape_large_tilt_right_sources {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (large : 35≤k) (qPos : 0<q) (qHi : q≤1)
    (wide : 1+(-k)*q≤0) (coverage : K≤1+2*(1-y) ∨ x+(-k)*(1-y)≤(-k)/3+2/3)
    (xLo : 0≤x) (yLo : 0<y) (yHi : y<1) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_contra trap
  have pNeg : -k<0 := by linarith only [large]
  have left : (-k)*y<x := (mul_neg_of_neg_of_pos pNeg yLo).trans_le xLo
  have xHi : x<y := right.trans_le (by simpa using mul_le_mul_of_nonneg_right qHi yLo.le)
  obtain ⟨nearLeft,leftAim,rightAim⟩ := ObtuseApexAllSpans.corners_of_trap
    geo pNeg qPos yLo yHi wide left right trap
  have atLeft : (-k,1)∈(ms 0).closedSegment := by simpa using nearLeft
  have span := near_interval_right_sources geo.near (by linarith only [large]) qPos
    geo.heights coverage xLo xHi yLo yHi right leftAim rightAim
  exact trap (escape_large_tilt_with_spans geo large qPos qHi
    (by linarith only [xLo,yLo]) xHi yLo yHi right (left_interval apex atLeft)
    (fun a h => by
      have low : nearRadiusFloor k x-k≤a := h.1
      rw [nearRadiusFloor,if_pos xLo] at low
      exact span a ⟨by linarith only [low],by linarith only [h.2]⟩))

private theorem direct_apex_dominates {m : Mirror} {k q a b : ℝ}
    (line : side m (-k) 0) (large : 35≤k) (qPos : 0<q) (qHi : q≤1)
    (positive : 0<b) (left : q*b≤a) :
    q*|(reflected m (a,-b)).2|<(reflected m (a,-b)).1 := by
  obtain ⟨hx,hy⟩ := ObtuseDirectTipEscape.reflection_coordinates line (a,-b)
  let w := reflected m (a,-b)
  change w.1*(1+(-k)*(-k))=((-k)*(-k)-1)*a+2*(-k)*(-b) at hx
  change w.2*(1+(-k)*(-k))=2*(-k)*a+(1-(-k)*(-k))*(-b) at hy
  have kPos : 0<k := by linarith only [large]
  have square : 0<k*k-1-2*k := by
    nlinarith only [mul_nonneg kPos.le (sub_nonneg.mpr large),large]
  have minus : 0<k*k-1-2*k*q := by
    have h := mul_le_mul_of_nonneg_left qHi (show 0≤2*k by linarith only [large])
    nlinarith only [square,h]
  have plus : 0<k*k-1+2*k*q := by
    nlinarith only [square,large,mul_pos kPos qPos]
  have aPos := (mul_pos qPos positive).trans_le left
  have den : 0≤1+k*k := (AcuteCapRates.denom_pos k).le
  have times := congrArg (fun z : ℝ => q*z) hy
  have lower : 0<(w.1-q*w.2)*(1+k*k) := by
    have reduced := mul_le_mul_of_nonneg_left left plus.le
    have pos := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) kPos)
      (mul_pos (by nlinarith only [sq_nonneg q] : 0<1+q*q) positive)
    nlinarith only [hx,times,reduced,pos]
  have upper : 0<(w.1+q*w.2)*(1+k*k) := by
    have pos := add_pos (mul_pos minus aPos)
      (mul_pos (show 0<2*k+q*(k*k-1) by
        nlinarith only [large,mul_pos qPos (show 0<k*k-1 by linarith only [square,large])]) positive)
    nlinarith only [hx,times,pos]
  have absEq : |q*w.2|=q*|w.2| := by rw [abs_mul,abs_of_nonneg qPos.le]
  rw [←absEq]
  exact abs_lt.mpr ⟨by linarith only [pos_of_mul_pos_left upper den],
    by linarith only [pos_of_mul_pos_left lower den]⟩

/-- A sufficiently leftward source can escape by aiming directly at
the apex, independently of both horizontal segment extents and heights. -/
theorem escape_large_tilt_direct_left_normalized {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (large : 35≤k) (qPos : 0<q) (qHi : q≤1)
    (yLo : 0<y) (yBelow : y<1) (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment) (west : x≤-q*y) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have pNeg : -k<0 := by linarith only [large]
  let r : Ray := ⟨(x,y),(-x,-y)⟩
  have moving : r.direction≠(0,0) := fun eq => by
    have hy := congrArg Prod.snd eq
    change -y=0 at hy
    linarith only [hy,yLo]
  have reaches : advance r.origin r.direction 1=(0,0) := by
    apply Prod.ext <;> dsimp [r,advance] <;> ring
  have pStrict : 0<sideValue (-k) r.origin := sub_pos.mpr left
  have qStrict : sideValue q r.origin<0 := sub_neg.mpr right
  have start : InTriangle (-k) q 1 r.origin := ⟨pStrict.le,qStrict.le,yBelow.le⟩
  have stop : InTriangle (-k) q 1 (0,0) := by simp [InTriangle,sideValue]
  have first := first_folded_left geo one_pos reaches apex stop start pStrict qStrict (by norm_num)
  have direct := direct_apex_dominates geo.left large qPos qHi yLo
    (show q*y≤ -x by linarith only [west])
  have tail := ReflectingApexDrift.escape geo pNeg qPos one_pos
    (r:=afterHit r (ms 0) 1) (Or.inl reaches) direct
  exact ⟨r.direction,moving,escape_prepend_hit first tail⟩

/-- The two far-corner projections bracket the required near-mirror span. -/
theorem near_span_from_corner_aims {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (kPos : 0<k) (qPos : 0<q) (qHi : q≤1)
    (yBelow : y<1) (xHi : x<y) (center : -q*y<x)
    (coverage : K≤1+2*(1-y) ∨ y≤2/3) (left : (-k)*y<x) (right : x<q*y)
    (leftAim : (x+(1-y)*((-k)*K-x)/(K-y),1)∈(ms 2).closedSegment)
    (rightAim : (x+(1-y)*(q*K-x)/(K-y),1)∈(ms 2).closedSegment) :
    ∀ a∈Set.Icc (nearRadiusFloor k x-k) (-1/3:ℝ), (a,1)∈(ms 2).closedSegment := by
  have d : 0<K-y := sub_pos.mpr (yBelow.trans geo.heights)
  have n : 0<1-y := sub_pos.mpr yBelow
  have leftBound : x+(1-y)*((-k)*K-x)/(K-y)≤nearRadiusFloor k x-k := by
    rcases coverage with short | yHi
    · have formula : x+(1-y)*((-k)*K-x)/(K-y)=-k+((K-1)/(K-y))*(x+k*y) := by
        field_simp [d.ne']
        ring
      rw [formula]
      have ratio : (K-1)/(K-y)≤(2/3:ℝ) := (div_le_iff₀ d).mpr (by linarith only [short])
      have growth : 0≤x+k*y := by linarith only [left]
      have t := mul_le_mul_of_nonneg_left yBelow.le kPos.le
      have amount : x+k*y≤x+k := by linarith only [t]
      have bound := (mul_le_mul_of_nonneg_right ratio growth).trans
        (mul_le_mul_of_nonneg_left amount (by norm_num : (0:ℝ)≤2/3))
      unfold nearRadiusFloor
      split <;> linarith only [bound,xHi,yBelow]
    · have leftSmall : (-k)*K-x≤(-k)*(K-y) := by nlinarith only [left]
      have product := mul_le_mul_of_nonneg_left leftSmall n.le
      have compare : (1-y)*((-k)*K-x)/(K-y)≤(-k)*(1-y) :=
        (div_le_iff₀ d).mpr (by nlinarith only [product])
      have heightTerm := mul_le_mul_of_nonneg_left yHi kPos.le
      by_cases positive : 0≤x
      · rw [nearRadiusFloor,if_pos positive]
        linarith only [compare,heightTerm,xHi,yHi]
      · rw [nearRadiusFloor,if_neg positive]
        linarith only [compare,heightTerm,lt_of_not_ge positive]
  have rightBound : (-1/3:ℝ)≤x+(1-y)*(q*K-x)/(K-y) := by
    have formula : x+(1-y)*(q*K-x)/(K-y)=q+((K-1)/(K-y))*(x-q*y) := by
      field_simp [d.ne']
      ring
    rw [formula]
    rcases coverage with short | yHi
    · have ratio : (K-1)/(K-y)≤(2/3:ℝ) := (div_le_iff₀ d).mpr (by linarith only [short])
      have controlled := mul_le_mul_of_nonpos_right ratio (sub_neg.mpr right).le
      have cap := mul_le_mul_of_nonneg_left yBelow.le qPos.le
      nlinarith only [controlled,cap,center,qHi]
    · have ratio : (K-1)/(K-y)≤1 := (div_le_one d).mpr (by linarith only [yBelow])
      have controlled := mul_le_mul_of_nonpos_right ratio (sub_neg.mpr right).le
      have cap := mul_le_mul_of_nonneg_left yHi qPos.le
      nlinarith only [controlled,cap,center,qHi]
  intro a h
  have low := ((ObtuseCornerReduction.horizontal_closed geo.near _).mp leftAim).1
  have hi := ((ObtuseCornerReduction.horizontal_closed geo.near _).mp rightAim).2
  exact (ObtuseCornerReduction.horizontal_closed geo.near a).mpr
    ⟨low.trans (leftBound.trans h.1),h.2.trans (rightBound.trans hi)⟩

/-- Every launch point whose height or far-level separation satisfies
one of the bounds admits a physical escape for arbitrary segment lengths. -/
theorem escape_large_tilt_triangle_normalized {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (large : 35≤k) (qPos : 0<q) (qHi : q≤1)
    (wide : 1+(-k)*q≤0) (yLo : 0<y) (yBelow : y<1)
    (coverage : K≤1+2*(1-y) ∨ y≤2/3) (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have kPos : 0<k := by linarith only [large]
  have pNeg : -k<0 := neg_neg_of_pos kPos
  by_cases west : x≤-q*y
  · exact escape_large_tilt_direct_left_normalized geo large qPos qHi
      yLo yBelow left right apex west
  · by_contra trap
    have center : -q*y<x := by linarith only [west]
    have factor := mul_le_mul_of_nonneg_right qHi yLo.le
    have xLo : -y≤x := by linarith only [center,factor]
    have xHi : x<y := by linarith only [right,factor]
    obtain ⟨nearLeft,leftAim,rightAim⟩ := ObtuseApexAllSpans.corners_of_trap
      geo pNeg qPos yLo yBelow wide left right trap
    have atLeft : (-k,1)∈(ms 0).closedSegment := by simpa using nearLeft
    have span := near_span_from_corner_aims geo kPos qPos qHi yBelow xHi center coverage
      left right leftAim rightAim
    exact trap (escape_large_tilt_with_spans geo large qPos qHi xLo xHi yLo yBelow right
      (left_interval apex atLeft) span)

#print axioms escape_large_tilt_with_spans
#print axioms escape_large_tilt
#print axioms escape_large_tilt_right_sources
#print axioms escape_large_tilt_direct_left_normalized
#print axioms escape_large_tilt_triangle_normalized

end OMA.S_mo_286155.AdaptiveApex
