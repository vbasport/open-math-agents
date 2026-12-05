import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMainBox 1 (10773/1024) (86635/8192) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMainBox 1 (86635/8192) (87067/8192) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMainBox 1 (87067/8192) (87481/8192) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMainBox 1 (87481/8192) (87877/8192) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMainBox 1 (87877/8192) (1379/128) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMainBox 1 (1379/128) (44309/4096) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMainBox 1 (44309/4096) (22241/2048) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMainBox 1 (22241/2048) (89295/8192) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMainBox 1 (89295/8192) (89611/8192) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMainBox 1 (89611/8192) (89941/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMainBox 1 (89941/8192) (90315/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMainBox 1 (90315/8192) (90739/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMainBox 1 (90739/8192) (45591/4096) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMainBox 1 (45591/4096) (11451/1024) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMainBox 1 (11451/1024) (92017/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMainBox 1 (92017/8192) (92409/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMainBox 1 (92409/8192) (92785/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMainBox 1 (92785/8192) (46573/4096) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMainBox 1 (46573/4096) (23373/2048) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMainBox 1 (23373/2048) (733/64) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

theorem projectedMainPart09 : ProjectionCover rightMainBox 1 (10773/1024) (733/64) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
