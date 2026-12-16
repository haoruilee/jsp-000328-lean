/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import JSP000328.SieveCore

set_option autoImplicit false

namespace JSP000328

/-- Packed 22-prime factorial remainder checkpoint at the start of chunk 12. -/
def cp12Start : ℕ := 336533374527276017558576212996084875618572072922864552635904779337654077116478576659716129206066156159937
/-- Packed 22-prime factorial remainder checkpoint at the end of chunk 12. -/
def cp12End : ℕ := 1813926674852028938069135563762612521858848624225632938098358701163349874285478724892056805275496728566950

theorem chunk_12_ok :
    checkChunk 24577 24577 25000 cp12Start cp12End = true := by
  decide +kernel

end JSP000328
