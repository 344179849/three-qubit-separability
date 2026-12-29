import Cut
namespace Rank15
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000
def cert1 : List Packet := [
  ⟨(fun i => if i=0 then 1 else 0),(fun _ => 0),(fun i => if i=12 then 2 else if i=10 then -1 else 0),(fun _ => 0),20,false⟩,
  ⟨(fun i => if i=0 then 2 else 0),(fun i => if i=1 then -1 else 0),(fun i => if i=8 then 1 else 0),(fun i => if i=12 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=0 then 1 else 0),(fun _ => 0),(fun i => if i=12 then 2 else if i=6 then -1 else 0),(fun _ => 0),20,false⟩,
  ⟨(fun i => if i=0 then 2 else 0),(fun i => if i=1 then -1 else 0),(fun i => if i=4 then 1 else 0),(fun i => if i=12 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=0 then 2 else 0),(fun i => if i=1 then -1 else 0),(fun i => if i=2 then 1 else 0),(fun i => if i=12 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=0 then 2 else 0),(fun i => if i=1 then -2 else 0),(fun i => if i=8 then 1 else 0),(fun i => if i=10 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=0 then 1 else 0),(fun _ => 0),(fun i => if i=10 then 2 else if i=6 then -2 else 0),(fun _ => 0),20,false⟩,
  ⟨(fun i => if i=0 then 2 else 0),(fun i => if i=1 then -2 else 0),(fun i => if i=4 then 1 else 0),(fun i => if i=10 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=0 then 2 else 0),(fun i => if i=1 then -2 else 0),(fun i => if i=2 then 1 else 0),(fun i => if i=10 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=1 then 2 else 0),(fun i => if i=0 then -2 else 0),(fun i => if i=6 then 1 else 0),(fun i => if i=8 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=1 then 1 else 0),(fun _ => 0),(fun i => if i=8 then 2 else if i=4 then -2 else 0),(fun _ => 0),20,false⟩,
  ⟨(fun i => if i=1 then 1 else 0),(fun _ => 0),(fun i => if i=8 then 2 else if i=2 then -2 else 0),(fun _ => 0),20,false⟩,
  ⟨(fun i => if i=0 then 2 else 0),(fun i => if i=1 then -2 else 0),(fun i => if i=4 then 1 else 0),(fun i => if i=6 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=0 then 2 else 0),(fun i => if i=1 then -2 else 0),(fun i => if i=2 then 1 else 0),(fun i => if i=6 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=1 then 1 else 0),(fun _ => 0),(fun i => if i=4 then 2 else if i=2 then -2 else 0),(fun _ => 0),20,false⟩,
  ⟨(fun i => if i=0 then 1 else 0),(fun _ => 0),(fun i => if i=0 then 1 else 0),(fun _ => 0),420,false⟩,
  ⟨(fun i => if i=1 then 1 else 0),(fun _ => 0),(fun i => if i=0 then 1 else 0),(fun _ => 0),420,false⟩,
  ⟨(fun i => if i=0 then 1 else 0),(fun _ => 0),(fun i => if i=2 then 1 else 0),(fun _ => 0),180,false⟩,
  ⟨(fun i => if i=0 then 1 else 0),(fun _ => 0),(fun i => if i=4 then 1 else 0),(fun _ => 0),180,false⟩,
  ⟨(fun i => if i=1 then 1 else 0),(fun _ => 0),(fun i => if i=6 then 1 else 0),(fun _ => 0),180,false⟩,
  ⟨(fun i => if i=0 then 1 else 0),(fun _ => 0),(fun i => if i=8 then 1 else 0),(fun _ => 0),180,false⟩,
  ⟨(fun i => if i=1 then 1 else 0),(fun _ => 0),(fun i => if i=10 then 1 else 0),(fun _ => 0),180,false⟩,
  ⟨(fun i => if i=1 then 1 else 0),(fun _ => 0),(fun i => if i=12 then 1 else 0),(fun _ => 0),360,false⟩,
  ⟨(fun i => if i=0 then 1 else 0),(fun _ => 0),(fun i => if i=14 then 1 else 0),(fun _ => 0),420,false⟩,
  ⟨(fun i => if i=1 then 1 else 0),(fun _ => 0),(fun i => if i=14 then 1 else 0),(fun _ => 0),420,false⟩]
theorem cut1 : cutSep 1 K := by
  apply from_cert 1 cert1
  intro i j
  fin_cases i <;> fin_cases j <;> decide
end Rank15
