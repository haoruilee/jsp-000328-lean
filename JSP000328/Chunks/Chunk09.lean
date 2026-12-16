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

/-- Packed 22-prime factorial remainder checkpoint at the start of chunk 09. -/
def cp09Start : ℕ := 80078081696457638167261491418867536876354075374872683873214946766378992814829947395674804812221155970683
/-- Packed 22-prime factorial remainder checkpoint at the end of chunk 09. -/
def cp09End : ℕ := 3484219904317203905131688927267325764351417519580400529706579105482677457986701031272016919154744844504549

theorem chunk_09_ok :
    checkChunk 18433 18433 20480 cp09Start cp09End = true := by
  decide +kernel

end JSP000328
