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

/-- Packed 22-prime factorial remainder checkpoint at the start of chunk 08. -/
def cp08Start : ℕ := 320315617334764518136720059792979121990109168039784979992398212379804685693644975096429354894221228582073
/-- Packed 22-prime factorial remainder checkpoint at the end of chunk 08. -/
def cp08End : ℕ := 80078081696457638167261491418867536876354075374872683873214946766378992814829947395674804812221155970683

theorem chunk_08_ok :
    checkChunk 16385 16385 18432 cp08Start cp08End = true := by
  decide +kernel

end JSP000328
