# jq --stream -cse -f fleet-object.jq
# Regular jq parsing keeps only the last value of a repeated key. Check
# every path first. A leaf or empty collection supplies its path directly;
# the end of a non-empty collection gives the path of its last child.
map(if length == 2 then .[0] else .[0][:-1] end) as $paths |
if ($paths | length) != ($paths | unique | length) then
  error("Repeated fleet field or response")
else
  [fromstream(.[])] |
  if length == 1 and (.[0] | type == "object") then .[0]
  else error("Expected one fleet object") end
end
