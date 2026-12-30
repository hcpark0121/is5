#!/bin/sh
# Print the files of the web page as OCaml strings
one() { printf 'let %s = {page|' "$1"; cat "../docs/$2"; printf '|page}\n'; }
one index index.html
one css app.css
one text text.js
one formula formula.js
one app app.js
