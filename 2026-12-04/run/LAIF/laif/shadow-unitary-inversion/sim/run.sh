#!/bin/bash
# run.sh <cmd...>: nice 15, 1200 s alarm, kill if RSS > 3 GB (macOS has no ulimit -v)
nice -n 15 perl -e 'alarm 1200; exec @ARGV' "$@" &
P=$!
while kill -0 $P 2>/dev/null; do
  R=$(ps -o rss= -p $P 2>/dev/null | tr -d ' ')
  if [ -n "$R" ] && [ "$R" -gt 3000000 ]; then echo "RSS cap hit ($R KB), killing $P"; kill $P; fi
  sleep 1
done
wait $P
