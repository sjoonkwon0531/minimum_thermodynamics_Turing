#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake env sh recheck.sh
