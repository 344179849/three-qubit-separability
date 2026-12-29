import Cut
namespace Rank15
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000
def cert2 : List Packet := [
  ⟨(fun i => if i=0 then 2 else 0),(fun i => if i=2 then -1 else 0),(fun i => if i=8 then 1 else 0),(fun i => if i=12 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=0 then 1 else 0),(fun _ => 0),(fun i => if i=12 then 2 else if i=9 then -1 else 0),(fun _ => 0),20,false⟩,
  ⟨(fun i => if i=0 then 2 else 0),(fun i => if i=2 then -1 else 0),(fun i => if i=4 then 1 else 0),(fun i => if i=12 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=0 then 1 else 0),(fun _ => 0),(fun i => if i=12 then 2 else if i=5 then -1 else 0),(fun _ => 0),20,false⟩,
  ⟨(fun i => if i=0 then 2 else 0),(fun i => if i=2 then -1 else 0),(fun i => if i=1 then 1 else 0),(fun i => if i=12 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=2 then 2 else 0),(fun i => if i=0 then -2 else 0),(fun i => if i=9 then 1 else 0),(fun i => if i=8 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=2 then 1 else 0),(fun _ => 0),(fun i => if i=8 then 2 else if i=4 then -2 else 0),(fun _ => 0),20,false⟩,
  ⟨(fun i => if i=2 then 2 else 0),(fun i => if i=0 then -2 else 0),(fun i => if i=5 then 1 else 0),(fun i => if i=8 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=2 then 1 else 0),(fun _ => 0),(fun i => if i=8 then 2 else if i=1 then -2 else 0),(fun _ => 0),20,false⟩,
  ⟨(fun i => if i=0 then 2 else 0),(fun i => if i=2 then -2 else 0),(fun i => if i=4 then 1 else 0),(fun i => if i=9 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=0 then 1 else 0),(fun _ => 0),(fun i => if i=9 then 2 else if i=5 then -2 else 0),(fun _ => 0),20,false⟩,
  ⟨(fun i => if i=0 then 2 else 0),(fun i => if i=2 then -2 else 0),(fun i => if i=1 then 1 else 0),(fun i => if i=9 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=2 then 2 else 0),(fun i => if i=0 then -2 else 0),(fun i => if i=5 then 1 else 0),(fun i => if i=4 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=2 then 1 else 0),(fun _ => 0),(fun i => if i=4 then 2 else if i=1 then -2 else 0),(fun _ => 0),20,false⟩,
  ⟨(fun i => if i=0 then 2 else 0),(fun i => if i=2 then -2 else 0),(fun i => if i=1 then 1 else 0),(fun i => if i=5 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=0 then 1 else 0),(fun _ => 0),(fun i => if i=0 then 1 else 0),(fun _ => 0),420,false⟩,
  ⟨(fun i => if i=0 then 1 else 0),(fun _ => 0),(fun i => if i=1 then 1 else 0),(fun _ => 0),180,false⟩,
  ⟨(fun i => if i=2 then 1 else 0),(fun _ => 0),(fun i => if i=0 then 1 else 0),(fun _ => 0),420,false⟩,
  ⟨(fun i => if i=0 then 1 else 0),(fun _ => 0),(fun i => if i=4 then 1 else 0),(fun _ => 0),180,false⟩,
  ⟨(fun i => if i=2 then 1 else 0),(fun _ => 0),(fun i => if i=5 then 1 else 0),(fun _ => 0),180,false⟩,
  ⟨(fun i => if i=0 then 1 else 0),(fun _ => 0),(fun i => if i=8 then 1 else 0),(fun _ => 0),180,false⟩,
  ⟨(fun i => if i=2 then 1 else 0),(fun _ => 0),(fun i => if i=9 then 1 else 0),(fun _ => 0),180,false⟩,
  ⟨(fun i => if i=0 then 1 else 0),(fun _ => 0),(fun i => if i=13 then 1 else 0),(fun _ => 0),420,false⟩,
  ⟨(fun i => if i=2 then 1 else 0),(fun _ => 0),(fun i => if i=12 then 1 else 0),(fun _ => 0),360,false⟩,
  ⟨(fun i => if i=2 then 1 else 0),(fun _ => 0),(fun i => if i=13 then 1 else 0),(fun _ => 0),420,false⟩]
theorem cut2 : cutSep 2 K := by
  apply from_cert 2 cert2
  intro i j
  fin_cases i <;> fin_cases j <;> decide
end Rank15
